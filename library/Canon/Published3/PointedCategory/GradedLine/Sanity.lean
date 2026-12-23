import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Published3.PointedCategory.GradedLine
import Canon.Published3.PointedCategory.SignBicharacter

/-!
# Tests of the category of graded lines

* The category is a full braided subcategory of the category of graded vector spaces with the
  abelian cocycle `(1, b)` (`toVecG`, `fullyFaithful`, `braided`).
* It is skeletal, with the expected spaces of morphisms.
* The braiding, the classes of simple objects, the duals, the twists and the dimensions.
* Every ribbon structure comes from a function `θ` (`exists_ribbonOfTwist`).
-/

namespace Published3.GradedLine.Sanity

open CategoryTheory MonoidalCategory TensorCat groupCohomology

universe u v

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {b : G →* G →* kˣ}

/-! ### Graded vector spaces -/

/-- The abelian cocycle `(1, b)`. -/
abbrev cocycle (b : G →* G →* kˣ) : mulAbelianCocycles₃ G kˣ :=
  mulAbelianCocycles₃.ofBicharacter (fun x y => b x y) (fun x y z => by rw [map_mul]; rfl)
    fun x y z => map_mul (b x) y z

/-- A line as a graded vector space with one basis vector. -/
abbrev toVecG (b : G →* G →* kˣ) :
    GradedLine b ⥤ VecG k (mulAbelianCocycles₃.toCocycle (cocycle b)) where
  obj x := VecG.single k _ x.degree
  map {x y} f := VecG.ofMat (fun _ _ => f.1) fun _ _ h => f.2 h
  map_id x := VecG.hom_ext fun _ _ => rfl
  map_comp f g := VecG.hom_ext fun _ _ => by
    rw [VecG.mat_comp_apply]
    simp
    rfl

theorem degPreserving_refl {x y : GradedLine b} (h : x.degree = y.degree) :
    VecG.Obj.DegPreserving ((toVecG b).obj x) ((toVecG b).obj y) (Equiv.refl PUnit) :=
  fun _ => h.symm

theorem map_scalarIso_hom {x y : GradedLine b} (h : x.degree = y.degree) (a : kˣ) :
    (toVecG b).map (scalarIso h a).hom =
      VecG.mono (Equiv.refl PUnit) (degPreserving_refl h) fun _ => (a : k) :=
  VecG.hom_ext fun p q => by
    change (a : k) = if p = q then (a : k) else 0
    rw [if_pos rfl]

theorem degPreserving (x y : GradedLine b) : VecG.Obj.DegPreserving
    ((toVecG b).obj x ⊗ (toVecG b).obj y) ((toVecG b).obj (x ⊗ y)) (Equiv.prodPUnit PUnit) :=
  fun _ => rfl

/-- The tensor product of two lines. -/
def tensorIso (x y : GradedLine b) :
    (toVecG b).obj x ⊗ (toVecG b).obj y ≅ (toVecG b).obj (x ⊗ y) :=
  VecG.monoIso (Equiv.prodPUnit PUnit) (degPreserving x y) fun _ => 1

theorem tensorIso_hom (x y : GradedLine b) :
    (tensorIso x y).hom = VecG.mono (Equiv.prodPUnit PUnit) (degPreserving x y) fun _ => 1 :=
  VecG.mono_congr (he := degPreserving x y) (fun _ => rfl) fun _ => Units.val_one

/-- The category of graded lines is a monoidal subcategory. -/
def coreMonoidal (b : G →* G →* kˣ) : (toVecG b).CoreMonoidal where
  εIso := Iso.refl _
  μIso := tensorIso
  μIso_hom_natural_left {x y} f z := VecG.hom_ext fun p q => by
    rw [tensorIso_hom, tensorIso_hom, VecG.mat_comp_mono, VecG.mat_mono_comp,
      VecG.mat_whiskerRight, if_pos (Subsingleton.elim (α := PUnit) _ _)]
    exact mul_comm _ _
  μIso_hom_natural_right {x y} z f := VecG.hom_ext fun p q => by
    rw [tensorIso_hom, tensorIso_hom, VecG.mat_comp_mono, VecG.mat_mono_comp,
      VecG.mat_whiskerLeft, if_pos (Subsingleton.elim (α := PUnit) _ _)]
    exact mul_comm _ _
  associativity x y z := by
    have h := map_scalarIso_hom (b := b) (x := (x ⊗ y) ⊗ z) (y := x ⊗ y ⊗ z)
      (mul_assoc x.degree y.degree z.degree) 1
    rw [tensorIso_hom, tensorIso_hom, tensorIso_hom, tensorIso_hom,
      VecG.mono_whiskerRight, VecG.whiskerLeft_mono, VecG.associator_hom_eq, VecG.mono_comp_mono,
      VecG.mono_comp_mono]
    refine (congrArg (_ ≫ _ ≫ ·) h).trans ?_
    rw [VecG.mono_comp_mono, VecG.mono_comp_mono]
    refine VecG.mono_congr (fun _ => rfl) fun _ => ?_
    change (1 : k) * (1 * ((1 : kˣ) : k)) = ((1 : kˣ) : k) * (1 * 1)
    rw [Units.val_one]
  left_unitality x := by
    have h := map_scalarIso_hom (b := b) (x := 𝟙_ _ ⊗ x) (y := x) (one_mul x.degree) 1
    rw [tensorIso_hom, VecG.leftUnitor_hom_eq]
    refine Eq.trans ?_ (congrArg (_ ≫ _ ≫ ·) h).symm
    rw [VecG.mono_comp_mono, Iso.refl_hom, id_whiskerRight, Category.id_comp]
    refine VecG.mono_congr (fun _ => rfl) fun _ => ?_
    change (((1 : kˣ)⁻¹ : kˣ) : k) = 1 * ((1 : kˣ) : k)
    simp
  right_unitality x := by
    have h := map_scalarIso_hom (b := b) (x := x ⊗ 𝟙_ _) (y := x) (mul_one x.degree) 1
    rw [tensorIso_hom, VecG.rightUnitor_hom_eq]
    refine Eq.trans ?_ (congrArg (_ ≫ _ ≫ ·) h).symm
    rw [VecG.mono_comp_mono, Iso.refl_hom, whiskerLeft_id, Category.id_comp]
    refine VecG.mono_congr (fun _ => rfl) fun _ => ?_
    change ((1 : kˣ) : k) = 1 * ((1 : kˣ) : k)
    simp

instance monoidal (b : G →* G →* kˣ) : (toVecG b).Monoidal :=
  (coreMonoidal b).toMonoidal

/-- The embedding preserves the braiding. -/
instance braided (b : G →* G →* kˣ) : (toVecG b).Braided where
  braided x y := by
    have h := map_scalarIso_hom (b := b) (x := x ⊗ y) (y := y ⊗ x)
      (mul_comm x.degree y.degree) (b x.degree y.degree)
    change (tensorIso x y).hom ≫ _ = _ ≫ (tensorIso y x).hom
    rw [tensorIso_hom, tensorIso_hom]
    refine (congrArg (_ ≫ ·) h).trans ?_
    change _ = (VecG.braidingIso _ _ _).hom ≫ _
    rw [VecG.mono_comp_mono, VecG.braidingIso_hom, VecG.mono_comp_mono]
    refine VecG.mono_congr (fun _ => rfl) fun _ => ?_
    exact (one_mul _).trans (mul_one _).symm

/-- The embedding is full and faithful. -/
def fullyFaithful (b : G →* G →* kˣ) : (toVecG b).FullyFaithful where
  preimage f := ⟨VecG.mat f PUnit.unit PUnit.unit, fun h => VecG.mat_eq_zero f h⟩
  map_preimage _ := VecG.hom_ext fun _ _ => rfl
  preimage_map _ := rfl

/-! ### Lines and their morphisms -/

/-- Isomorphic lines are equal: the category is skeletal. -/
theorem eq_of_iso {x y : GradedLine b} (e : x ≅ y) : x = y := by
  cases x
  cases y
  exact congrArg GradedLine.mk (degree_eq_of_iso e)

/-- The scalars are the morphisms between two lines of the same degree. -/
noncomputable def homEquiv {x y : GradedLine b} (h : x.degree = y.degree) : (x ⟶ y) ≃ₗ[k] k :=
  LinearEquiv.ofBijective (scalars x y).subtype
    ⟨Subtype.val_injective, fun c => ⟨⟨c, fun h' => absurd h h'⟩, rfl⟩⟩

/-- The morphisms between two lines form a space of dimension one or zero. -/
theorem finrank_hom [DecidableEq G] (x y : GradedLine b) :
    Module.finrank k (x ⟶ y) = if x.degree = y.degree then 1 else 0 := by
  split_ifs with h
  · exact (homEquiv h).finrank_eq.trans (Module.finrank_self k)
  · have : Subsingleton (x ⟶ y) := ⟨fun f g => Subtype.ext ((f.2 h).trans (g.2 h).symm)⟩
    exact Module.finrank_zero_of_subsingleton

/-- The class of a line corresponds to its degree. -/
theorem simpleClassEquiv_mk (x : GradedLine b) :
    simpleClassEquiv b (SimpleClass.mk x) = x.degree :=
  rfl

/-! ### The braiding -/

/-- The braiding is symmetric exactly when `b(g, h) b(h, g) = 1` for all `g` and `h`. -/
theorem braiding_comp_braiding_iff :
    (∀ x y : GradedLine b, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y)) ↔
      ∀ g h, b g h * b h g = 1 :=
  ⟨fun H g h => Units.ext (congrArg Subtype.val (H ⟨g⟩ ⟨h⟩)), fun H x y =>
    Subtype.ext (congrArg Units.val (H x.degree y.degree))⟩

/-- In the three-fermion category the exchange of `ψ₁` with `ψ₂` is `-1`. -/
theorem braiding_psi (x y : GradedLine (threeFermionSign ℚ))
    (hx : x.degree = Multiplicative.ofAdd (1, 0)) (hy : y.degree = Multiplicative.ofAdd (0, 1)) :
    (β_ x y).hom.1 = -1 := by
  change (threeFermionSign ℚ x.degree y.degree : ℚ) = -1
  rw [hx, hy]
  change ((Int.castRingHom ℚ) ((-1 : ℤˣ) ^ (1 * 0 + 0 * 1 + 1 * 1 : ZMod 2) : ℤˣ)) = -1
  simp

/-! ### Duals -/

/-- The coevaluation of a line is the scalar `1`. -/
theorem coevaluation (x : GradedLine b) : (exactPairing x).coevaluation'.1 = 1 :=
  rfl

/-- The evaluation of a line is the scalar `1`. -/
theorem evaluation (x : GradedLine b) : (exactPairing x).evaluation'.1 = 1 :=
  rfl

/-- The degree of the dual of a line is the inverse of its degree. -/
theorem degree_rightDual (x : GradedLine b) : (xᘁ : GradedLine b).degree = x.degree⁻¹ :=
  rfl

/-! ### Ribbon structures -/

/-- The dimension of a line. -/
theorem dim_ribbonOfTwist (θ : G → kˣ) (hmul hinv) (x : GradedLine b) :
    (@RibbonCategory.dim _ _ _ _ _ (ribbonOfTwist (b := b) θ hmul hinv) x).1 =
      θ x.degree * b x.degree x.degree⁻¹ := by
  change (1 : k) * (θ x.degree * (((1 : kˣ)⁻¹ : kˣ) * (1 * (((1 : kˣ)⁻¹ : kˣ) *
    (b x.degree x.degree⁻¹ * (1 * 1))))) * 1) = _
  simp

/-- The scalar of the twist of a line in a ribbon structure. -/
def twistUnit (R : RibbonCategory (GradedLine b)) (g : G) : kˣ where
  val := (R.twist ⟨g⟩).hom.1
  inv := (R.twist ⟨g⟩).inv.1
  val_inv := congrArg Subtype.val (R.twist ⟨g⟩).hom_inv_id
  inv_val := congrArg Subtype.val (R.twist ⟨g⟩).inv_hom_id

/-- Every ribbon structure on the category of graded lines is of this form. -/
theorem exists_ribbonOfTwist (R : RibbonCategory (GradedLine b)) :
    ∃ θ hmul hinv, ∀ x,
      (R.twist x).hom = ((ribbonOfTwist (b := b) θ hmul hinv).twist x).hom := by
  refine ⟨twistUnit R, fun g h => Units.ext ?_, fun g => Units.ext ?_, fun x => rfl⟩
  · have h1 : (R.twist ((⟨g⟩ : GradedLine b) ⊗ ⟨h⟩)).hom.1 =
        b g h * (b h g * ((R.twist ⟨g⟩).hom.1 * (R.twist ⟨h⟩).hom.1)) :=
      congrArg Subtype.val (R.twist_tensor ⟨g⟩ ⟨h⟩)
    refine h1.trans ?_
    change _ = (b g h : k) * b h g * (R.twist ⟨g⟩).hom.1 * (R.twist ⟨h⟩).hom.1
    ring
  · have h1 : (R.twist ⟨g⁻¹⟩).hom.1 = ((1 : kˣ)⁻¹ : kˣ) *
        (1 * ((R.twist ⟨g⟩).hom.1 * (((1 : kˣ)⁻¹ : kˣ) * (1 * 1)))) :=
      congrArg Subtype.val (R.twist_rightDual ⟨g⟩)
    refine h1.trans ?_
    change _ = (R.twist ⟨g⟩).hom.1
    simp

end Published3.GradedLine.Sanity
