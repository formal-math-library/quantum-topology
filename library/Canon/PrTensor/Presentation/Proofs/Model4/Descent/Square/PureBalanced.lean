import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneInterchange

/-!
# The pure balancing of a lift is natural and balanced

In a plane take `i ≤ j ≤ l` and `p ≤ q ≤ r`. A bifunctor `H` on the two tall boxes and a bifunctor
`K` on the two wide boxes that agree on the four small boxes, compatibly with the balancings over
`[q, q]`, give on six pure cells a comparison of `H (r · d, r')` with `H (r, d · r')`. It is
natural in the six cells and commutes with the three balancings over `[q, q]` taken at once.

## Main results

* `BraidedDualizability.BrTensModel.Plane.pureBalance`: the comparison on pure cells.
* `BraidedDualizability.BrTensModel.Plane.pureBalance_naturality`: it is natural.
* `BraidedDualizability.BrTensModel.Plane.pureBalance_balanced`: it commutes with the balancings.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u v

namespace Plane

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] (A : Plane k P Q)
  {i j l : P} (h : i ≤ j) (h' : j ≤ l) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)
  {L : Type v} [Category.{u} L]
  (H : A.Cell i j h p r (g.trans g') ⥤ A.Cell j l h' p r (g.trans g') ⥤ L)
  (K : A.Cell i l (h.trans h') p q g ⥤ A.Cell i l (h.trans h') q r g' ⥤ L)
  (e : ∀ (m : A.Cell i j h p q g) (m' : A.Cell j l h' p q g) (n : A.Cell i j h q r g')
    (n' : A.Cell j l h' q r g'),
    (H.obj (A.vmul g g' h m n)).obj (A.vmul g g' h' m' n') ≅
      (K.obj ((A.row p q g).mul h h' m m')).obj ((A.row q r g').mul h h' n n'))

/-- The comparison on six pure cells: reassociate in the two short rows. -/
def pureBalance (x : A.Cell i j h p q g) (s : A.Cell j j le_rfl p q g)
    (x' : A.Cell j l h' p q g) (y : A.Cell i j h q r g') (t : A.Cell j j le_rfl q r g')
    (y' : A.Cell j l h' q r g') :
    (H.obj ((A.row p r (g.trans g')).mul h le_rfl (A.vmul g g' h x y)
        (A.vmul g g' le_rfl s t))).obj (A.vmul g g' h' x' y') ≅
      (H.obj (A.vmul g g' h x y)).obj ((A.row p r (g.trans g')).mul le_rfl h'
        (A.vmul g g' le_rfl s t) (A.vmul g g' h' x' y')) :=
  (H.mapIso (A.interchange g g' h le_rfl x y s t)).app _ ≪≫
    e ((A.row p q g).mul h le_rfl x s) x' ((A.row q r g').mul h le_rfl y t) y' ≪≫
    (K.mapIso ((A.row p q g).assoc h le_rfl h' x s x')).app _ ≪≫
    (K.obj _).mapIso ((A.row q r g').assoc h le_rfl h' y t y') ≪≫
    (e x ((A.row p q g).mul le_rfl h' s x') y ((A.row q r g').mul le_rfl h' t y')).symm ≪≫
    (H.obj _).mapIso (A.interchange g g' le_rfl h' s t x' y').symm

theorem pureBalance_hom (x : A.Cell i j h p q g) (s : A.Cell j j le_rfl p q g)
    (x' : A.Cell j l h' p q g) (y : A.Cell i j h q r g') (t : A.Cell j j le_rfl q r g')
    (y' : A.Cell j l h' q r g') :
    (A.pureBalance h h' g g' H K e x s x' y t y').hom =
      bimap H (A.interchange g g' h le_rfl x y s t).hom (𝟙 _) ≫
        (e ((A.row p q g).mul h le_rfl x s) x' ((A.row q r g').mul h le_rfl y t) y').hom ≫
        bimap K ((A.row p q g).assoc h le_rfl h' x s x').hom
          ((A.row q r g').assoc h le_rfl h' y t y').hom ≫
        (e x ((A.row p q g).mul le_rfl h' s x') y ((A.row q r g').mul le_rfl h' t y')).inv ≫
        bimap H (𝟙 _) (A.interchange g g' le_rfl h' s t x' y').inv := by
  simp [pureBalance, bimap]

variable (henat : ∀ {m₁ m₂ : A.Cell i j h p q g} (f : m₁ ⟶ m₂) {m₁' m₂' : A.Cell j l h' p q g}
    (f' : m₁' ⟶ m₂') {n₁ n₂ : A.Cell i j h q r g'} (w : n₁ ⟶ n₂)
    {n₁' n₂' : A.Cell j l h' q r g'} (w' : n₁' ⟶ n₂'),
    bimap H ((A.vprod g g').map h f w) ((A.vprod g g').map h' f' w') ≫ (e m₂ m₂' n₂ n₂').hom =
      (e m₁ m₁' n₁ n₁').hom ≫
        bimap K ((A.row p q g).mulHom h h' f f') ((A.row q r g').mulHom h h' w w'))
include henat

/-- The comparison on pure cells is natural in the six cells. -/
theorem pureBalance_naturality
    {x₁ x₂ : A.Cell i j h p q g} (fx : x₁ ⟶ x₂) {s₁ s₂ : A.Cell j j le_rfl p q g} (fs : s₁ ⟶ s₂)
    {x₁' x₂' : A.Cell j l h' p q g} (fx' : x₁' ⟶ x₂')
    {y₁ y₂ : A.Cell i j h q r g'} (fy : y₁ ⟶ y₂) {t₁ t₂ : A.Cell j j le_rfl q r g'} (ft : t₁ ⟶ t₂)
    {y₁' y₂' : A.Cell j l h' q r g'} (fy' : y₁' ⟶ y₂') :
    bimap H ((A.row p r (g.trans g')).mulHom h le_rfl ((A.vprod g g').map h fx fy)
          ((A.vprod g g').map le_rfl fs ft)) ((A.vprod g g').map h' fx' fy') ≫
        (A.pureBalance h h' g g' H K e x₂ s₂ x₂' y₂ t₂ y₂').hom =
      (A.pureBalance h h' g g' H K e x₁ s₁ x₁' y₁ t₁ y₁').hom ≫
        bimap H ((A.vprod g g').map h fx fy) ((A.row p r (g.trans g')).mulHom le_rfl h'
          ((A.vprod g g').map le_rfl fs ft) ((A.vprod g g').map h' fx' fy')) := by
  let R := A.row p r (g.trans g')
  let R₁ := A.row p q g
  let R₂ := A.row q r g'
  have n₁ : bimap H (R.mulHom h le_rfl ((A.vprod g g').map h fx fy)
          ((A.vprod g g').map le_rfl fs ft)) ((A.vprod g g').map h' fx' fy') ≫
        bimap H (A.interchange g g' h le_rfl x₂ y₂ s₂ t₂).hom (𝟙 _) =
      bimap H (A.interchange g g' h le_rfl x₁ y₁ s₁ t₁).hom (𝟙 _) ≫
        bimap H ((A.vprod g g').map h (R₁.mulHom h le_rfl fx fs) (R₂.mulHom h le_rfl fy ft))
          ((A.vprod g g').map h' fx' fy') := by
    rw [bimap_comp, bimap_comp, Category.comp_id, Category.id_comp]
    exact congrArg (fun v => bimap H v _) (A.interchange_naturality g g' h le_rfl fx fy fs ft)
  have n₂ : bimap K (R₁.mulHom h h' (R₁.mulHom h le_rfl fx fs) fx')
        (R₂.mulHom h h' (R₂.mulHom h le_rfl fy ft) fy') ≫
        bimap K (R₁.assoc h le_rfl h' x₂ s₂ x₂').hom (R₂.assoc h le_rfl h' y₂ t₂ y₂').hom =
      bimap K (R₁.assoc h le_rfl h' x₁ s₁ x₁').hom (R₂.assoc h le_rfl h' y₁ t₁ y₁').hom ≫
        bimap K (R₁.mulHom h h' fx (R₁.mulHom le_rfl h' fs fx'))
          (R₂.mulHom h h' fy (R₂.mulHom le_rfl h' ft fy')) := by
    rw [bimap_comp, bimap_comp]
    congr 1
    · exact R₁.assoc_naturality h le_rfl h' fx fs fx'
    · exact R₂.assoc_naturality h le_rfl h' fy ft fy'
  have n₃ : bimap K (R₁.mulHom h h' fx (R₁.mulHom le_rfl h' fs fx'))
          (R₂.mulHom h h' fy (R₂.mulHom le_rfl h' ft fy')) ≫
        (e x₂ (R₁.mul le_rfl h' s₂ x₂') y₂ (R₂.mul le_rfl h' t₂ y₂')).inv =
      (e x₁ (R₁.mul le_rfl h' s₁ x₁') y₁ (R₂.mul le_rfl h' t₁ y₁')).inv ≫
        bimap H ((A.vprod g g').map h fx fy) ((A.vprod g g').map h' (R₁.mulHom le_rfl h' fs fx')
          (R₂.mulHom le_rfl h' ft fy')) := by
    rw [Iso.comp_inv_eq, Category.assoc, henat, Iso.inv_hom_id_assoc]
  have n₄ : bimap H ((A.vprod g g').map h fx fy) ((A.vprod g g').map h'
          (R₁.mulHom le_rfl h' fs fx') (R₂.mulHom le_rfl h' ft fy')) ≫
        bimap H (𝟙 _) (A.interchange g g' le_rfl h' s₂ t₂ x₂' y₂').inv =
      bimap H (𝟙 _) (A.interchange g g' le_rfl h' s₁ t₁ x₁' y₁').inv ≫
        bimap H ((A.vprod g g').map h fx fy) (R.mulHom le_rfl h'
          ((A.vprod g g').map le_rfl fs ft) ((A.vprod g g').map h' fx' fy')) := by
    rw [bimap_comp, bimap_comp, Category.comp_id, Category.id_comp]
    exact congrArg (bimap H _) (A.interchange_inv_naturality g g' le_rfl h' fs ft fx' fy')
  rw [pureBalance_hom, pureBalance_hom]
  simp only [Category.assoc]
  rw [reassoc_of% n₁, reassoc_of% (henat (R₁.mulHom h le_rfl fx fs) fx'
    (R₂.mulHom h le_rfl fy ft) fy'), reassoc_of% n₂, reassoc_of% n₃, n₄]

variable (bal : ∀ (X : A.Cell i l (h.trans h') p q g) (c : A.Cell i l (h.trans h') q q le_rfl)
    (Y : A.Cell i l (h.trans h') q r g'),
    (K.obj (A.vmul g le_rfl (h.trans h') X c)).obj Y ≅
      (K.obj X).obj (A.vmul le_rfl g' (h.trans h') c Y))
  (hbal : ∀ {X X'} (f : X ⟶ X') {c c'} (w : c ⟶ c') {Y Y'} (z : Y ⟶ Y'),
    bimap K ((A.vprod g le_rfl).map (h.trans h') f w) z ≫ (bal X' c' Y').hom =
      (bal X c Y).hom ≫ bimap K f ((A.vprod le_rfl g').map (h.trans h') w z))
  (hsq : ∀ (m : A.Cell i j h p q g) (c : A.Cell i j h q q le_rfl) (n : A.Cell i j h q r g')
    (m' : A.Cell j l h' p q g) (c' : A.Cell j l h' q q le_rfl) (n' : A.Cell j l h' q r g'),
    bimap H (A.vassoc g le_rfl g' h m c n).hom (A.vassoc g le_rfl g' h' m' c' n').hom ≫
        (e m m' (A.vmul le_rfl g' h c n) (A.vmul le_rfl g' h' c' n')).hom =
      (e (A.vmul g le_rfl h m c) (A.vmul g le_rfl h' m' c') n n').hom ≫
        bimap K (A.interchange g le_rfl h h' m c m' c').hom (𝟙 _) ≫
        (bal ((A.row p q g).mul h h' m m') ((A.row q q le_rfl).mul h h' c c')
          ((A.row q r g').mul h h' n n')).hom ≫
        bimap K (𝟙 _) (A.interchange le_rfl g' h h' c n c' n').inv)
include hbal hsq

/-- The comparison on pure cells commutes with the three balancings over `[q, q]` at once. -/
theorem pureBalance_balanced (x : A.Cell i j h p q g) (c₁ : A.Cell i j h q q le_rfl)
    (y : A.Cell i j h q r g') (s : A.Cell j j le_rfl p q g) (c₀ : A.Cell j j le_rfl q q le_rfl)
    (t : A.Cell j j le_rfl q r g') (x' : A.Cell j l h' p q g) (c₂ : A.Cell j l h' q q le_rfl)
    (y' : A.Cell j l h' q r g') :
    bimap H ((A.row p r (g.trans g')).mulHom h le_rfl (A.vassoc g le_rfl g' h x c₁ y).hom
          (A.vassoc g le_rfl g' le_rfl s c₀ t).hom) (A.vassoc g le_rfl g' h' x' c₂ y').hom ≫
        (A.pureBalance h h' g g' H K e x s x' (A.vmul le_rfl g' h c₁ y)
          (A.vmul le_rfl g' le_rfl c₀ t) (A.vmul le_rfl g' h' c₂ y')).hom =
      (A.pureBalance h h' g g' H K e (A.vmul g le_rfl h x c₁) (A.vmul g le_rfl le_rfl s c₀)
          (A.vmul g le_rfl h' x' c₂) y t y').hom ≫
        bimap H (A.vassoc g le_rfl g' h x c₁ y).hom
          ((A.row p r (g.trans g')).mulHom le_rfl h' (A.vassoc g le_rfl g' le_rfl s c₀ t).hom
            (A.vassoc g le_rfl g' h' x' c₂ y').hom) := by
  let R₁ := A.row p q g
  let R₂ := A.row q r g'
  let R₀ := A.row q q le_rfl
  let V := A.vprod g g'
  let Vl := A.vprod g le_rfl
  let Vr := A.vprod le_rfl g'
  -- the associator along `Q` of a composite in the first two rows
  have va₁ : (A.row p r (g.trans g')).mulHom h le_rfl (A.vassoc g le_rfl g' h x c₁ y).hom
        (A.vassoc g le_rfl g' le_rfl s c₀ t).hom ≫
        (A.interchange g g' h le_rfl x (A.vmul le_rfl g' h c₁ y) s
          (A.vmul le_rfl g' le_rfl c₀ t)).hom =
      (A.interchange g g' h le_rfl (A.vmul g le_rfl h x c₁) y (A.vmul g le_rfl le_rfl s c₀) t).hom ≫
        V.map h (A.interchange g le_rfl h le_rfl x c₁ s c₀).hom (𝟙 _) ≫
          (A.vassoc g le_rfl g' h (R₁.mul h le_rfl x s) (R₀.mul h le_rfl c₁ c₀)
            (R₂.mul h le_rfl y t)).hom ≫
            V.map h (𝟙 _) (A.interchange le_rfl g' h le_rfl c₁ y c₀ t).inv := by
    have c := A.vassoc_comp g le_rfl g' h le_rfl x c₁ y s c₀ t
    rw [reassoc_of% c, CollageProduct.map_comp, Category.id_comp, Iso.hom_inv_id,
      CollageProduct.map_id, Category.comp_id]
  -- the associator along `Q` of a composite in the last two rows
  have va₂ : (A.row p r (g.trans g')).mulHom le_rfl h' (A.vassoc g le_rfl g' le_rfl s c₀ t).hom
        (A.vassoc g le_rfl g' h' x' c₂ y').hom =
      (A.interchange g g' le_rfl h' (A.vmul g le_rfl le_rfl s c₀) t (A.vmul g le_rfl h' x' c₂)
          y').hom ≫
        V.map h' (A.interchange g le_rfl le_rfl h' s c₀ x' c₂).hom (𝟙 _) ≫
          (A.vassoc g le_rfl g' h' (R₁.mul le_rfl h' s x') (R₀.mul le_rfl h' c₀ c₂)
            (R₂.mul le_rfl h' t y')).hom ≫
            V.map h' (𝟙 _) (A.interchange le_rfl g' le_rfl h' c₀ t c₂ y').inv ≫
              (A.interchange g g' le_rfl h' s (A.vmul le_rfl g' le_rfl c₀ t) x'
                (A.vmul le_rfl g' h' c₂ y')).inv := by
    have c := A.vassoc_comp g le_rfl g' le_rfl h' s c₀ t x' c₂ y'
    rw [reassoc_of% c, CollageProduct.map_comp_assoc, Category.id_comp, Iso.hom_inv_id,
      CollageProduct.map_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  -- the interchange with the middle row respects the associators
  have il : R₁.mulHom h h' (A.interchange g le_rfl h le_rfl x c₁ s c₀).hom (𝟙 _) ≫
        (A.interchange g le_rfl h h' (R₁.mul h le_rfl x s) (R₀.mul h le_rfl c₁ c₀) x' c₂).hom ≫
          Vl.map (h.trans h') (R₁.assoc h le_rfl h' x s x').hom
            (R₀.assoc h le_rfl h' c₁ c₀ c₂).hom =
      (R₁.assoc h le_rfl h' (A.vmul g le_rfl h x c₁) (A.vmul g le_rfl le_rfl s c₀)
          (A.vmul g le_rfl h' x' c₂)).hom ≫
        R₁.mulHom h h' (𝟙 _) (A.interchange g le_rfl le_rfl h' s c₀ x' c₂).hom ≫
          (A.interchange g le_rfl h h' x c₁ (R₁.mul le_rfl h' s x')
            (R₀.mul le_rfl h' c₀ c₂)).hom := by
    rw [Collage.mulHom_id_left, Collage.mulHom_id_right]
    exact (A.vprod g le_rfl).interchange_assoc h le_rfl h' x c₁ s c₀ x' c₂
  have ir : (A.interchange le_rfl g' h h' (R₀.mul h le_rfl c₁ c₀) (R₂.mul h le_rfl y t) c₂ y').inv ≫
        R₂.mulHom h h' (A.interchange le_rfl g' h le_rfl c₁ y c₀ t).inv (𝟙 _) ≫
          (R₂.assoc h le_rfl h' (A.vmul le_rfl g' h c₁ y) (A.vmul le_rfl g' le_rfl c₀ t)
            (A.vmul le_rfl g' h' c₂ y')).hom =
      Vr.map (h.trans h') (R₀.assoc h le_rfl h' c₁ c₀ c₂).hom (R₂.assoc h le_rfl h' y t y').hom ≫
        (A.interchange le_rfl g' h h' c₁ y (R₀.mul le_rfl h' c₀ c₂)
            (R₂.mul le_rfl h' t y')).inv ≫
          R₂.mulHom h h' (𝟙 _) (A.interchange le_rfl g' le_rfl h' c₀ t c₂ y').inv := by
    have c := (A.vprod le_rfl g').interchange_assoc h le_rfl h' c₁ y c₀ t c₂ y'
    have : Epi (R₂.mulHom h h' (A.interchange le_rfl g' h le_rfl c₁ y c₀ t).hom
        (𝟙 (A.vmul le_rfl g' h' c₂ y'))) :=
      (inferInstance : Epi (R₂.mulIso h h' (A.interchange le_rfl g' h le_rfl c₁ y c₀ t)
        (Iso.refl _)).hom)
    rw [Iso.inv_comp_eq, ← cancel_epi (R₂.mulHom h h'
      (A.interchange le_rfl g' h le_rfl c₁ y c₀ t).hom (𝟙 _)), Collage.mulHom_comp_assoc,
      Iso.hom_inv_id, Category.id_comp, Collage.mulHom_id, Category.id_comp,
      Collage.mulHom_id_right, reassoc_of% c, Iso.hom_inv_id_assoc, Collage.mulHom_id_left,
      ← Collage.mulLeft_comp, Iso.hom_inv_id]
    simp [Collage.mulLeft]
    rfl
  -- the two sides pass the same square, moved along the associators of the short rows
  let M := R₁.mul h le_rfl x s
  let C := R₀.mul h le_rfl c₁ c₀
  let N := R₂.mul h le_rfl y t
  let M' := R₁.mul le_rfl h' s x'
  let C' := R₀.mul le_rfl h' c₀ c₂
  let N' := R₂.mul le_rfl h' t y'
  -- moving the balancing past the associators
  have mid : bimap K (R₁.mulHom h h' (A.interchange g le_rfl h le_rfl x c₁ s c₀).hom (𝟙 _) ≫
        (A.interchange g le_rfl h h' M C x' c₂).hom) (𝟙 _) ≫
      (bal (R₁.mul h h' M x') (R₀.mul h h' C c₂) (R₂.mul h h' N y')).hom ≫
      bimap K (𝟙 _) ((A.interchange le_rfl g' h h' C N c₂ y').inv ≫
        R₂.mulHom h h' (A.interchange le_rfl g' h le_rfl c₁ y c₀ t).inv (𝟙 _)) ≫
      bimap K (R₁.assoc h le_rfl h' x s x').hom
        (R₂.assoc h le_rfl h' (A.vmul le_rfl g' h c₁ y) (A.vmul le_rfl g' le_rfl c₀ t)
          (A.vmul le_rfl g' h' c₂ y')).hom =
    bimap K (R₁.assoc h le_rfl h' (A.vmul g le_rfl h x c₁) (A.vmul g le_rfl le_rfl s c₀)
        (A.vmul g le_rfl h' x' c₂)).hom (R₂.assoc h le_rfl h' y t y').hom ≫
      bimap K (R₁.mulHom h h' (𝟙 _) (A.interchange g le_rfl le_rfl h' s c₀ x' c₂).hom ≫
        (A.interchange g le_rfl h h' x c₁ M' C').hom) (𝟙 _) ≫
      (bal (R₁.mul h h' x M') (R₀.mul h h' c₁ C') (R₂.mul h h' y N')).hom ≫
      bimap K (𝟙 _) ((A.interchange le_rfl g' h h' c₁ y C' N').inv ≫
        R₂.mulHom h h' (𝟙 _) (A.interchange le_rfl g' le_rfl h' c₀ t c₂ y').inv) := by
    rw [bimap_comp, Category.id_comp, Category.assoc, ir, bimap_comp_assoc, Category.comp_id,
      ← il]
    have n := hbal (R₁.assoc h le_rfl h' x s x').hom (R₀.assoc h le_rfl h' c₁ c₀ c₂).hom
      (R₂.assoc h le_rfl h' y t y').hom
    have sp : bimap K (R₁.mulHom h h' (A.interchange g le_rfl h le_rfl x c₁ s c₀).hom (𝟙 _) ≫
          (A.interchange g le_rfl h h' M C x' c₂).hom ≫
            Vl.map (h.trans h') (R₁.assoc h le_rfl h' x s x').hom
              (R₀.assoc h le_rfl h' c₁ c₀ c₂).hom) (R₂.assoc h le_rfl h' y t y').hom =
        bimap K (R₁.mulHom h h' (A.interchange g le_rfl h le_rfl x c₁ s c₀).hom (𝟙 _) ≫
          (A.interchange g le_rfl h h' M C x' c₂).hom) (𝟙 _) ≫
        bimap K (Vl.map (h.trans h') (R₁.assoc h le_rfl h' x s x').hom
          (R₀.assoc h le_rfl h' c₁ c₀ c₂).hom) (R₂.assoc h le_rfl h' y t y').hom := by
      rw [bimap_comp, Category.id_comp, Category.assoc]
    rw [sp, Category.assoc, reassoc_of% n, bimap_comp, Category.comp_id]
  have first : bimap H ((A.row p r (g.trans g')).mulHom h le_rfl
        (A.vassoc g le_rfl g' h x c₁ y).hom (A.vassoc g le_rfl g' le_rfl s c₀ t).hom)
        (A.vassoc g le_rfl g' h' x' c₂ y').hom ≫
      bimap H (A.interchange g g' h le_rfl x (A.vmul le_rfl g' h c₁ y) s
        (A.vmul le_rfl g' le_rfl c₀ t)).hom (𝟙 _) ≫
      (e M x' (R₂.mul h le_rfl (A.vmul le_rfl g' h c₁ y) (A.vmul le_rfl g' le_rfl c₀ t))
        (A.vmul le_rfl g' h' c₂ y')).hom =
    bimap H (A.interchange g g' h le_rfl (A.vmul g le_rfl h x c₁) y
        (A.vmul g le_rfl le_rfl s c₀) t).hom (𝟙 _) ≫
      (e (R₁.mul h le_rfl (A.vmul g le_rfl h x c₁) (A.vmul g le_rfl le_rfl s c₀))
        (A.vmul g le_rfl h' x' c₂) N y').hom ≫
      bimap K (R₁.mulHom h h' (A.interchange g le_rfl h le_rfl x c₁ s c₀).hom (𝟙 _) ≫
        (A.interchange g le_rfl h h' M C x' c₂).hom) (𝟙 _) ≫
      (bal (R₁.mul h h' M x') (R₀.mul h h' C c₂) (R₂.mul h h' N y')).hom ≫
      bimap K (𝟙 _) ((A.interchange le_rfl g' h h' C N c₂ y').inv ≫
        R₂.mulHom h h' (A.interchange le_rfl g' h le_rfl c₁ y c₀ t).inv (𝟙 _)) := by
    rw [bimap_comp_assoc, va₁, Category.comp_id]
    -- split the first argument
    have sp : ∀ {a b c d : A.Cell i j h p r (g.trans g')} {a₀ : A.Cell i j h p r (g.trans g')}
        (f₀ : a₀ ⟶ a) (f₁ : a ⟶ b) (f₂ : b ⟶ c) (f₃ : c ⟶ d)
        {z z' : A.Cell j l h' p r (g.trans g')} (w : z ⟶ z'),
        bimap H (f₀ ≫ f₁ ≫ f₂ ≫ f₃) w =
          bimap H f₀ (𝟙 z) ≫ bimap H f₁ (𝟙 z) ≫ bimap H f₂ w ≫ bimap H f₃ (𝟙 z') := by
      intros; simp [bimap_comp]
    rw [sp]
    simp only [Category.assoc]
    have e₃ := henat (𝟙 M) (𝟙 x') (A.interchange le_rfl g' h le_rfl c₁ y c₀ t).inv
      (𝟙 (A.vmul le_rfl g' h' c₂ y'))
    rw [CollageProduct.map_id, Collage.mulHom_id] at e₃
    have e₁ := henat (A.interchange g le_rfl h le_rfl x c₁ s c₀).hom
      (𝟙 (A.vmul g le_rfl h' x' c₂)) (𝟙 N) (𝟙 y')
    rw [CollageProduct.map_id, Collage.mulHom_id] at e₁
    rw [e₃, reassoc_of% (hsq M C N x' c₂ y'), reassoc_of% e₁, bimap_comp, Category.comp_id,
      bimap_comp_assoc, Category.comp_id]
  have last : bimap K (R₁.mulHom h h' (𝟙 _) (A.interchange g le_rfl le_rfl h' s c₀ x' c₂).hom ≫
        (A.interchange g le_rfl h h' x c₁ M' C').hom) (𝟙 _) ≫
      (bal (R₁.mul h h' x M') (R₀.mul h h' c₁ C') (R₂.mul h h' y N')).hom ≫
      bimap K (𝟙 _) ((A.interchange le_rfl g' h h' c₁ y C' N').inv ≫
        R₂.mulHom h h' (𝟙 _) (A.interchange le_rfl g' le_rfl h' c₀ t c₂ y').inv) ≫
      (e x M' (A.vmul le_rfl g' h c₁ y) (R₂.mul le_rfl h' (A.vmul le_rfl g' le_rfl c₀ t)
        (A.vmul le_rfl g' h' c₂ y'))).inv ≫
      bimap H (𝟙 _) (A.interchange g g' le_rfl h' s (A.vmul le_rfl g' le_rfl c₀ t) x'
        (A.vmul le_rfl g' h' c₂ y')).inv =
    (e (A.vmul g le_rfl h x c₁) (R₁.mul le_rfl h' (A.vmul g le_rfl le_rfl s c₀)
        (A.vmul g le_rfl h' x' c₂)) y N').inv ≫
      bimap H (𝟙 _) (A.interchange g g' le_rfl h' (A.vmul g le_rfl le_rfl s c₀) t
        (A.vmul g le_rfl h' x' c₂) y').inv ≫
      bimap H (A.vassoc g le_rfl g' h x c₁ y).hom ((A.row p r (g.trans g')).mulHom le_rfl h'
        (A.vassoc g le_rfl g' le_rfl s c₀ t).hom (A.vassoc g le_rfl g' h' x' c₂ y').hom) := by
    rw [va₂, bimap_comp, Category.id_comp, Iso.inv_hom_id_assoc, Iso.eq_inv_comp]
    have sp : ∀ {a b c d : A.Cell j l h' p r (g.trans g')} {a₀ : A.Cell j l h' p r (g.trans g')}
        (f₁ : a ⟶ b) (f₂ : b ⟶ c) (f₃ : c ⟶ d) (f₄ : d ⟶ a₀)
        {z z' : A.Cell i j h p r (g.trans g')} (w : z ⟶ z'),
        bimap H w (f₁ ≫ f₂ ≫ f₃ ≫ f₄) =
          bimap H (𝟙 z) f₁ ≫ bimap H w f₂ ≫ bimap H (𝟙 z') f₃ ≫ bimap H (𝟙 z') f₄ := by
      intros; simp [bimap_comp]
    rw [sp]
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    simp only [Category.assoc]
    rw [← cancel_mono (e x M' (A.vmul le_rfl g' h c₁ y)
      (R₂.mul le_rfl h' (A.vmul le_rfl g' le_rfl c₀ t) (A.vmul le_rfl g' h' c₂ y'))).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have e₃ := henat (𝟙 x) (𝟙 M') (𝟙 (A.vmul le_rfl g' h c₁ y))
      (A.interchange le_rfl g' le_rfl h' c₀ t c₂ y').inv
    rw [CollageProduct.map_id, Collage.mulHom_id] at e₃
    have e₁ := henat (𝟙 (A.vmul g le_rfl h x c₁))
      (A.interchange g le_rfl le_rfl h' s c₀ x' c₂).hom (𝟙 y) (𝟙 N')
    rw [CollageProduct.map_id, Collage.mulHom_id] at e₁
    rw [e₃, reassoc_of% (hsq x c₁ y M' C' N'), reassoc_of% e₁, bimap_comp, Category.comp_id,
      bimap_comp_assoc, Category.comp_id]
  rw [pureBalance_hom, pureBalance_hom]
  simp only [Category.assoc]
  rw [reassoc_of% first, reassoc_of% mid, last]

end Plane

end BraidedDualizability.BrTensModel

end
