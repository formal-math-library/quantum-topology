import Canon.PrTensor.Presentation.Proofs.Model4.Descent.Square.Lift
import Canon.PrTensor.Presentation.Proofs.Model4.Descent.Square.PureBalanced

/-!
# Sliding the middle box of a square across a lift

The comparison `H ((m * n) ⬝ (a * b)) (m' * n') ≅ H (m * n) ((a * b) ⬝ (m' * n'))` of a lift on
sextuples is natural and commutes with sliding an object of any one of the three inner boxes.

## Main definitions and results

* `BraidedDualizability.BrTensModel.Plane.SquareLift.slide`: the comparison on sextuples.
* `BraidedDualizability.BrTensModel.Plane.SquareLift.slide_vassoc_left`, `slide_vassoc_middle`,
  `slide_vassoc_right`: compatibility with each of the three inner balancings.
-/

noncomputable section

open CategoryTheory Limits

open Canon (BalancedFunctor IsCocontinuousBilinear IsCocontinuousLinear)

namespace BraidedDualizability.BrTensModel.Plane.SquareLift

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A : Plane k P Q}
  {i j l : P} {h : i ≤ j} {h' : j ≤ l} {p q r : Q} {g : p ≤ q} {g' : q ≤ r}

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {K : BalancedFunctor k ((A.col i l (h.trans h')).Cell q q le_rfl)
    ((A.col i l (h.trans h')).Cell p q g) ((A.col i l (h.trans h')).Cell q r g') L}
  (S : SquareLift A h h' g g' K)

/-- The comparison on sextuples. -/
abbrev slide (m : A.Cell i j h p q g) (a : A.Cell j j le_rfl p q g) (m' : A.Cell j l h' p q g)
    (n : A.Cell i j h q r g') (b : A.Cell j j le_rfl q r g') (n' : A.Cell j l h' q r g') :
    (S.H.obj ((A.row p r (g.trans g')).mul h le_rfl (A.vmul g g' h m n)
        (A.vmul g g' le_rfl a b))).obj (A.vmul g g' h' m' n') ≅
      (S.H.obj (A.vmul g g' h m n)).obj ((A.row p r (g.trans g')).mul le_rfl h'
        (A.vmul g g' le_rfl a b) (A.vmul g g' h' m' n')) :=
  A.pureBalance h h' g g' S.H (boxFunctor K) S.comparison m a m' n b n'

/-- The comparison on sextuples is natural. -/
theorem slide_naturality {m₁ m₂ : A.Cell i j h p q g} (f : m₁ ⟶ m₂)
    {a₁ a₂ : A.Cell j j le_rfl p q g} (f₁ : a₁ ⟶ a₂) {m₁' m₂' : A.Cell j l h' p q g}
    (f' : m₁' ⟶ m₂') {n₁ n₂ : A.Cell i j h q r g'} (e : n₁ ⟶ n₂)
    {b₁ b₂ : A.Cell j j le_rfl q r g'} (e₁ : b₁ ⟶ b₂) {n₁' n₂' : A.Cell j l h' q r g'}
    (e' : n₁' ⟶ n₂') :
    bimap S.H ((A.row p r (g.trans g')).mulHom h le_rfl ((A.vprod g g').map h f e)
          ((A.vprod g g').map le_rfl f₁ e₁)) ((A.vprod g g').map h' f' e') ≫
        (S.slide m₂ a₂ m₂' n₂ b₂ n₂').hom =
      (S.slide m₁ a₁ m₁' n₁ b₁ n₁').hom ≫
        bimap S.H ((A.vprod g g').map h f e) ((A.row p r (g.trans g')).mulHom le_rfl h'
          ((A.vprod g g').map le_rfl f₁ e₁) ((A.vprod g g').map h' f' e')) :=
  A.pureBalance_naturality h h' g g' S.H (boxFunctor K) S.comparison S.comparison_naturality
    f f₁ f' e e₁ e'

/-- The comparison on sextuples commutes with sliding in all three inner boxes at once. -/
theorem slide_vassoc (m : A.Cell i j h p q g) (c : A.Cell i j h q q le_rfl)
    (n : A.Cell i j h q r g') (a : A.Cell j j le_rfl p q g) (e : A.Cell j j le_rfl q q le_rfl)
    (b : A.Cell j j le_rfl q r g') (m' : A.Cell j l h' p q g) (c' : A.Cell j l h' q q le_rfl)
    (n' : A.Cell j l h' q r g') :
    bimap S.H ((A.row p r (g.trans g')).mulHom h le_rfl (A.vassoc g le_rfl g' h m c n).hom
          (A.vassoc g le_rfl g' le_rfl a e b).hom) (A.vassoc g le_rfl g' h' m' c' n').hom ≫
        (S.slide m a m' (A.vmul le_rfl g' h c n) (A.vmul le_rfl g' le_rfl e b)
          (A.vmul le_rfl g' h' c' n')).hom =
      (S.slide (A.vmul g le_rfl h m c) (A.vmul g le_rfl le_rfl a e) (A.vmul g le_rfl h' m' c')
          n b n').hom ≫
        bimap S.H (A.vassoc g le_rfl g' h m c n).hom
          ((A.row p r (g.trans g')).mulHom le_rfl h' (A.vassoc g le_rfl g' le_rfl a e b).hom
            (A.vassoc g le_rfl g' h' m' c' n').hom) :=
  A.pureBalance_balanced h h' g g' S.H (boxFunctor K) S.comparison S.comparison_naturality
    (boxBalance K) (boxBalance_naturality K) S.comparison_balance m c n a e b m' c' n'

/-- The left unitor along `Q` at the middle point, on a product of boxes. -/
abbrev vlu {i j : P} (h : i ≤ j) (y : A.Cell i j h q r g') :
    A.vmul le_rfl g' h ((A.vpoint q).cell i j h) y ⟶ y :=
  (A.vleftUnitor g' h).hom.app y

/-- The right unitor along `Q` at the middle point, on a product of boxes. -/
abbrev vru {i j : P} (h : i ≤ j) (x : A.Cell i j h p q g) :
    A.vmul g le_rfl h x ((A.vpoint q).cell i j h) ⟶ x :=
  (A.vrightUnitor g h).hom.app x

/-- Undoing a unit in a box: the associator is the two unitors. -/
theorem vassoc_vpoint {i j : P} (h : i ≤ j) (x : A.Cell i j h p q g) (y : A.Cell i j h q r g') :
    (A.vassoc g le_rfl g' h x ((A.vpoint q).cell i j h) y).hom ≫
        (A.vprod g g').map h (𝟙 x) (vlu (A := A) h y) =
      (A.vprod g g').map h (vru (A := A) h x) (𝟙 y) := by
  simpa [CollageProduct.map, bimap] using A.vtriangle g g' h x y

/-- Evaluation of a bifunctor on two isomorphisms is one. -/
theorem isIso_bimap {C D E : Type*} [Category C] [Category D] [Category E] (F : C ⥤ D ⥤ E)
    {X X' : C} (f : X ⟶ X') {Y Y' : D} (g : Y ⟶ Y') [IsIso f] [IsIso g] :
    IsIso (bimap F f g) :=
  inferInstanceAs (IsIso (_ ≫ _))

/-- Composing two isomorphisms of cells is one. -/
theorem isIso_mulHom (B : Collage k P) {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X X' : B.Cell i j h}
    (f : X ⟶ X') {Y Y' : B.Cell j l h'} (f' : Y ⟶ Y') [IsIso f] [IsIso f'] :
    IsIso (B.mulHom h h' f f') :=
  inferInstanceAs (IsIso (B.mulIso h h' (asIso f) (asIso f')).hom)

/-- The right unitor at the middle point on a pair is an isomorphism. -/
theorem isIso_map_rightUnitor {i j : P} (h : i ≤ j) (x : A.Cell i j h p q g)
    (y : A.Cell i j h q r g') :
    IsIso ((A.vprod g g').map h (vru (A := A) h x) (𝟙 y)) :=
  isIso_bimap _ _ _

/-- The comparison on sextuples commutes with sliding in the first inner box. -/
theorem slide_vassoc_left (m : A.Cell i j h p q g) (c : A.Cell i j h q q le_rfl)
    (n : A.Cell i j h q r g') (a : A.Cell j j le_rfl p q g) (b : A.Cell j j le_rfl q r g')
    (m' : A.Cell j l h' p q g) (n' : A.Cell j l h' q r g') :
    bimap S.H ((A.row p r (g.trans g')).mulHom h le_rfl (A.vassoc g le_rfl g' h m c n).hom
          (𝟙 (A.vmul g g' le_rfl a b))) (𝟙 (A.vmul g g' h' m' n')) ≫
        (S.slide m a m' (A.vmul le_rfl g' h c n) b n').hom =
      (S.slide (A.vmul g le_rfl h m c) a m' n b n').hom ≫
        bimap S.H (A.vassoc g le_rfl g' h m c n).hom (𝟙 _) := by
  have e := S.slide_vassoc m c n a ((A.vpoint q).cell j j le_rfl) b m'
    ((A.vpoint q).cell j l h') n'
  have N := S.slide_naturality (𝟙 m) (𝟙 a) (𝟙 m') (𝟙 (A.vmul le_rfl g' h c n))
    (vlu (A := A) le_rfl b) (vlu (A := A) h' n')
  have M := S.slide_naturality (𝟙 (A.vmul g le_rfl h m c))
    (vru (A := A) le_rfl a) (vru (A := A) h' m') (𝟙 n) (𝟙 b) (𝟙 n')
  rw [CollageProduct.map_id] at M N
  have := isIso_map_rightUnitor (g' := g') (A := A) le_rfl a b
  have := isIso_map_rightUnitor (g' := g') (A := A) h' m' n'
  have := isIso_mulHom (A.row p r (g.trans g')) h le_rfl
    (𝟙 (A.vmul g g' h (A.vmul g le_rfl h m c) n))
    ((A.vprod g g').map le_rfl (vru (A := A) le_rfl a) (𝟙 b))
  have := isIso_bimap S.H ((A.row p r (g.trans g')).mulHom h le_rfl
    (𝟙 (A.vmul g g' h (A.vmul g le_rfl h m c) n))
    ((A.vprod g g').map le_rfl (vru (A := A) le_rfl a) (𝟙 b)))
    ((A.vprod g g').map h' (vru (A := A) h' m') (𝟙 n'))
  rw [← cancel_epi (bimap S.H ((A.row p r (g.trans g')).mulHom h le_rfl
    (𝟙 (A.vmul g g' h (A.vmul g le_rfl h m c) n))
    ((A.vprod g g').map le_rfl (vru (A := A) le_rfl a) (𝟙 b)))
    ((A.vprod g g').map h' (vru (A := A) h' m') (𝟙 n'))),
    reassoc_of% M, bimap_comp, bimap_comp_assoc, Category.comp_id, Category.id_comp,
    Collage.mulHom_comp]
  simp only [Category.id_comp, Category.comp_id]
  rw [← vassoc_vpoint, ← vassoc_vpoint]
  conv_lhs => rw [← Category.comp_id (A.vassoc g le_rfl g' h m c n).hom, ← Collage.mulHom_comp,
    ← bimap_comp, Category.assoc, N, reassoc_of% e, bimap_comp, Collage.mulHom_comp,
    Category.comp_id]

/-- The comparison on sextuples commutes with sliding in the middle box. -/
theorem slide_vassoc_middle (m : A.Cell i j h p q g) (n : A.Cell i j h q r g')
    (a : A.Cell j j le_rfl p q g) (e₀ : A.Cell j j le_rfl q q le_rfl)
    (b : A.Cell j j le_rfl q r g') (m' : A.Cell j l h' p q g) (n' : A.Cell j l h' q r g') :
    bimap S.H ((A.row p r (g.trans g')).mulHom h le_rfl (𝟙 (A.vmul g g' h m n))
          (A.vassoc g le_rfl g' le_rfl a e₀ b).hom) (𝟙 (A.vmul g g' h' m' n')) ≫
        (S.slide m a m' n (A.vmul le_rfl g' le_rfl e₀ b) n').hom =
      (S.slide m (A.vmul g le_rfl le_rfl a e₀) m' n b n').hom ≫
        bimap S.H (𝟙 _) ((A.row p r (g.trans g')).mulHom le_rfl h'
          (A.vassoc g le_rfl g' le_rfl a e₀ b).hom (𝟙 (A.vmul g g' h' m' n'))) := by
  have e := S.slide_vassoc m ((A.vpoint q).cell i j h) n a e₀ b m'
    ((A.vpoint q).cell j l h') n'
  have N := S.slide_naturality (𝟙 m) (𝟙 a) (𝟙 m') (vlu (A := A) h n)
    (𝟙 (A.vmul le_rfl g' le_rfl e₀ b)) (vlu (A := A) h' n')
  have M := S.slide_naturality (vru (A := A) h m) (𝟙 (A.vmul g le_rfl le_rfl a e₀))
    (vru (A := A) h' m') (𝟙 n) (𝟙 b) (𝟙 n')
  rw [CollageProduct.map_id] at M N
  have := isIso_map_rightUnitor (g' := g') (A := A) h m n
  have := isIso_map_rightUnitor (g' := g') (A := A) h' m' n'
  have := isIso_mulHom (A.row p r (g.trans g')) h le_rfl
    ((A.vprod g g').map h (vru (A := A) h m) (𝟙 n))
    (𝟙 (A.vmul g g' le_rfl (A.vmul g le_rfl le_rfl a e₀) b))
  have := isIso_bimap S.H ((A.row p r (g.trans g')).mulHom h le_rfl
    ((A.vprod g g').map h (vru (A := A) h m) (𝟙 n))
    (𝟙 (A.vmul g g' le_rfl (A.vmul g le_rfl le_rfl a e₀) b)))
    ((A.vprod g g').map h' (vru (A := A) h' m') (𝟙 n'))
  rw [← cancel_epi (bimap S.H ((A.row p r (g.trans g')).mulHom h le_rfl
    ((A.vprod g g').map h (vru (A := A) h m) (𝟙 n))
    (𝟙 (A.vmul g g' le_rfl (A.vmul g le_rfl le_rfl a e₀) b)))
    ((A.vprod g g').map h' (vru (A := A) h' m') (𝟙 n'))),
    reassoc_of% M, bimap_comp, bimap_comp_assoc, Collage.mulHom_comp, Collage.mulHom_comp]
  simp only [Category.id_comp, Category.comp_id]
  rw [← vassoc_vpoint, ← vassoc_vpoint]
  conv_lhs => rw [← Category.comp_id (A.vassoc g le_rfl g' le_rfl a e₀ b).hom,
    ← Collage.mulHom_comp, ← bimap_comp, Category.assoc, N, reassoc_of% e, bimap_comp,
    Collage.mulHom_comp, Category.comp_id]

/-- The comparison on sextuples commutes with sliding in the last inner box. -/
theorem slide_vassoc_right (m : A.Cell i j h p q g) (n : A.Cell i j h q r g')
    (a : A.Cell j j le_rfl p q g) (b : A.Cell j j le_rfl q r g') (m' : A.Cell j l h' p q g)
    (c' : A.Cell j l h' q q le_rfl) (n' : A.Cell j l h' q r g') :
    bimap S.H (𝟙 ((A.row p r (g.trans g')).mul h le_rfl (A.vmul g g' h m n)
          (A.vmul g g' le_rfl a b))) (A.vassoc g le_rfl g' h' m' c' n').hom ≫
        (S.slide m a m' n b (A.vmul le_rfl g' h' c' n')).hom =
      (S.slide m a (A.vmul g le_rfl h' m' c') n b n').hom ≫
        bimap S.H (𝟙 _) ((A.row p r (g.trans g')).mulHom le_rfl h' (𝟙 (A.vmul g g' le_rfl a b))
          (A.vassoc g le_rfl g' h' m' c' n').hom) := by
  have e := S.slide_vassoc m ((A.vpoint q).cell i j h) n a ((A.vpoint q).cell j j le_rfl) b m'
    c' n'
  have N := S.slide_naturality (𝟙 m) (𝟙 a) (𝟙 m') (vlu (A := A) h n) (vlu (A := A) le_rfl b)
    (𝟙 (A.vmul le_rfl g' h' c' n'))
  have M := S.slide_naturality (vru (A := A) h m) (vru (A := A) le_rfl a)
    (𝟙 (A.vmul g le_rfl h' m' c')) (𝟙 n) (𝟙 b) (𝟙 n')
  rw [CollageProduct.map_id] at M N
  have := isIso_map_rightUnitor (g' := g') (A := A) h m n
  have := isIso_map_rightUnitor (g' := g') (A := A) le_rfl a b
  have := isIso_mulHom (A.row p r (g.trans g')) h le_rfl
    ((A.vprod g g').map h (vru (A := A) h m) (𝟙 n))
    ((A.vprod g g').map le_rfl (vru (A := A) le_rfl a) (𝟙 b))
  have := isIso_bimap S.H ((A.row p r (g.trans g')).mulHom h le_rfl
    ((A.vprod g g').map h (vru (A := A) h m) (𝟙 n))
    ((A.vprod g g').map le_rfl (vru (A := A) le_rfl a) (𝟙 b)))
    (𝟙 (A.vmul g g' h' (A.vmul g le_rfl h' m' c') n'))
  rw [← cancel_epi (bimap S.H ((A.row p r (g.trans g')).mulHom h le_rfl
    ((A.vprod g g').map h (vru (A := A) h m) (𝟙 n))
    ((A.vprod g g').map le_rfl (vru (A := A) le_rfl a) (𝟙 b)))
    (𝟙 (A.vmul g g' h' (A.vmul g le_rfl h' m' c') n'))),
    reassoc_of% M, bimap_comp, bimap_comp_assoc, Collage.mulHom_comp]
  simp only [Category.id_comp, Category.comp_id]
  rw [← vassoc_vpoint, ← vassoc_vpoint]
  conv_lhs => rw [← Category.comp_id (A.vassoc g le_rfl g' h' m' c' n').hom,
    ← Collage.mulHom_comp, ← bimap_comp, Category.assoc, N, reassoc_of% e, bimap_comp,
    Collage.mulHom_comp, Category.comp_id]

end BraidedDualizability.BrTensModel.Plane.SquareLift

end
