import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Comparisons of multiplicative families of functors across a point

A family of source cells has categories on the boxes of a preorder and associative composition.
A multimorphism into a collage is a functor on every box that commutes with composition. Products
of two or three collages and morphisms of collages are all of this kind. Where transformations
out of a long box are determined by composites through a point, a comparison of two multimorphisms
on the long box exists and is unique once it is given on the two short ones, and compatibility
spreads to the other ways of cutting the long box.

The associators and unitors along the second direction of a plane glued along the first are
comparisons of this kind.

## Main definitions

* `BraidedDualizability.BrTensModel.SourceCells`, `BraidedDualizability.BrTensModel.Multimorphism`.

## Main results

* `BraidedDualizability.BrTensModel.Multimorphism.existsUnique_compatible`: the long box.
* `BraidedDualizability.BrTensModel.Multimorphism.Compatible.of_cut_left`,
  `BraidedDualizability.BrTensModel.Multimorphism.Compatible.of_cut_right`: the other cuts.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

/-- Categories on the boxes of a preorder with an associative composition, and a class of functors
out of them which is closed under composing with a fixed factor. -/
structure SourceCells (k : Type u) [Field k] (P : Type) [Preorder P] where
  /-- The category of a box. -/
  cell : ∀ i j : P, i ≤ j → Type (u + 1)
  /-- It is a category. -/
  category : ∀ i j h, Category.{u} (cell i j h)
  /-- Composition. -/
  comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    cell i j h ⥤ cell j l h' ⥤ cell i l (h.trans h')
  /-- The associator. -/
  assoc : ∀ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (x : cell i j h)
    (y : cell j l h') (z : cell l p h''),
    ((comp (h.trans h') h'').obj (((comp h h').obj x).obj y)).obj z ≅
      ((comp h (h'.trans h'')).obj x).obj (((comp h' h'').obj y).obj z)
  /-- The functors out of a box that are taken into account. -/
  Good : ∀ {i j : P} (h : i ≤ j) {L : PrCode k}, (cell i j h ⥤ L.Obj) → Prop
  /-- They are closed under fixing a first factor. -/
  good_left : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : cell i j h) {L : PrCode k}
    {F : cell i l (h.trans h') ⥤ L.Obj},
    Good (h.trans h') F → Good h' ((comp h h').obj x ⋙ F)
  /-- They are closed under fixing a second factor. -/
  good_right : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (y : cell j l h') {L : PrCode k}
    {F : cell i l (h.trans h') ⥤ L.Obj},
    Good (h.trans h') F → Good h ((comp h h').flip.obj y ⋙ F)

instance {k : Type u} [Field k] {P : Type} [Preorder P] (S : SourceCells k P) (i j : P)
    (h : i ≤ j) : Category.{u} (S.cell i j h) :=
  S.category i j h

namespace SourceCells

variable {k : Type u} [Field k] {P : Type} [Preorder P] (S : SourceCells k P)

/-- Composition of objects. -/
abbrev mul {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : S.cell i j h) (y : S.cell j l h') :
    S.cell i l (h.trans h') :=
  ((S.comp h h').obj x).obj y

/-- Composition of morphisms. -/
abbrev mulMap {i j l : P} (h : i ≤ j) (h' : j ≤ l) {x x' : S.cell i j h} (f : x ⟶ x')
    {y y' : S.cell j l h'} (g : y ⟶ y') : S.mul h h' x y ⟶ S.mul h h' x' y' :=
  bimap (S.comp h h') f g

/-- Transformations of good functors out of a long box are the same as families on composites
through a point that are natural and commute with the associators at that point. -/
structure Determines {i j l : P} (h : i ≤ j) (h' : j ≤ l) : Prop where
  /-- Transformations agree if they do on composites. -/
  ext : ∀ {L : PrCode k} {F F' : S.cell i l (h.trans h') ⥤ L.Obj},
    S.Good (h.trans h') F → S.Good (h.trans h') F' → ∀ {η θ : F ⟶ F'},
      (∀ x y, η.app (S.mul h h' x y) = θ.app (S.mul h h' x y)) → η = θ
  /-- Balanced natural families on composites extend. -/
  exists_trans : ∀ {L : PrCode k} {F F' : S.cell i l (h.trans h') ⥤ L.Obj},
    S.Good (h.trans h') F → S.Good (h.trans h') F' →
    ∀ t : ∀ x y, F.obj (S.mul h h' x y) ⟶ F'.obj (S.mul h h' x y),
      (∀ {x x'} (f : x ⟶ x') {y y'} (g : y ⟶ y'),
        F.map (S.mulMap h h' f g) ≫ t x' y' = t x y ≫ F'.map (S.mulMap h h' f g)) →
      (∀ x c y, F.map (S.assoc h le_rfl h' x c y).hom ≫ t x (S.mul le_rfl h' c y) =
        t (S.mul h le_rfl x c) y ≫ F'.map (S.assoc h le_rfl h' x c y).hom) →
      ∃ η : F ⟶ F', ∀ x y, η.app (S.mul h h' x y) = t x y

end SourceCells

/-- Functors on all boxes into a collage that commute with composition. -/
structure Multimorphism {k : Type u} [Field k] {P : Type} [Preorder P] (S : SourceCells k P)
    (D : Collage k P) where
  /-- The functor on a box. -/
  app : ∀ (i j : P) (h : i ≤ j), S.cell i j h ⥤ (D.hom i j h).Obj
  /-- It is one of the functors taken into account. -/
  good : ∀ i j h, S.Good h (app i j h)
  /-- The exchange with composition. -/
  μ : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : S.cell i j h) (y : S.cell j l h'),
    D.mul h h' ((app i j h).obj x) ((app j l h').obj y) ≅
      (app i l (h.trans h')).obj (S.mul h h' x y)
  /-- The exchange is natural. -/
  μ_naturality : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) {x x' : S.cell i j h} (f : x ⟶ x')
    {y y' : S.cell j l h'} (g : y ⟶ y'),
    D.mulHom h h' ((app i j h).map f) ((app j l h').map g) ≫ (μ h h' x' y').hom =
      (μ h h' x y).hom ≫ (app i l (h.trans h')).map (S.mulMap h h' f g)
  /-- The exchange respects associators. -/
  μ_assoc : ∀ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (x : S.cell i j h)
    (y : S.cell j l h') (z : S.cell l p h''),
    D.mulRight (h.trans h') h'' (μ h h' x y).hom ((app l p h'').obj z) ≫
        (μ (h.trans h') h'' (S.mul h h' x y) z).hom ≫
          (app i p ((h.trans h').trans h'')).map (S.assoc h h' h'' x y z).hom =
      (D.assoc h h' h'' ((app i j h).obj x) ((app j l h').obj y) ((app l p h'').obj z)).hom ≫
        D.mulLeft h (h'.trans h'') ((app i j h).obj x) (μ h' h'' y z).hom ≫
          (μ h (h'.trans h'') x (S.mul h' h'' y z)).hom

namespace Multimorphism

variable {k : Type u} [Field k] {P : Type} [Preorder P] {S : SourceCells k P} {D : Collage k P}
  {Φ Ψ : Multimorphism S D}

/-- A natural comparison of two multimorphisms on one box. -/
abbrev Compar (Φ Ψ : Multimorphism S D) (i j : P) (h : i ≤ j) : Type (u + 1) :=
  Φ.app i j h ⟶ Ψ.app i j h

variable {i j l p : P}

/-- Comparisons on two composable boxes and on the long one commute with composition. -/
def Compatible {h : i ≤ j} {h' : j ≤ l} (a : Compar Φ Ψ i j h) (b : Compar Φ Ψ j l h')
    (c : Compar Φ Ψ i l (h.trans h')) : Prop :=
  ∀ x y, (Φ.μ h h' x y).hom ≫ c.app (S.mul h h' x y) =
    D.mulHom h h' (a.app x) (b.app y) ≫ (Ψ.μ h h' x y).hom

/-- The value that compatibility prescribes on a composite. -/
def crossed {h : i ≤ j} {h' : j ≤ l} (a : Compar Φ Ψ i j h) (b : Compar Φ Ψ j l h')
    (x : S.cell i j h) (y : S.cell j l h') :
    (Φ.app i l (h.trans h')).obj (S.mul h h' x y) ⟶
      (Ψ.app i l (h.trans h')).obj (S.mul h h' x y) :=
  (Φ.μ h h' x y).inv ≫ D.mulHom h h' (a.app x) (b.app y) ≫ (Ψ.μ h h' x y).hom

/-- Comparisons are compatible when the long one takes the prescribed values on composites. -/
theorem compatible_iff {h : i ≤ j} {h' : j ≤ l} {a : Compar Φ Ψ i j h} {b : Compar Φ Ψ j l h'}
    {c : Compar Φ Ψ i l (h.trans h')} :
    Compatible a b c ↔ ∀ x y, c.app (S.mul h h' x y) = crossed a b x y := by
  simp [Compatible, crossed, Iso.eq_inv_comp]

/-- The prescribed values are natural. -/
theorem crossed_naturality {h : i ≤ j} {h' : j ≤ l} (a : Compar Φ Ψ i j h)
    (b : Compar Φ Ψ j l h') {x x' : S.cell i j h} (f : x ⟶ x') {y y' : S.cell j l h'}
    (g : y ⟶ y') :
    (Φ.app i l (h.trans h')).map (S.mulMap h h' f g) ≫ crossed a b x' y' =
      crossed a b x y ≫ (Ψ.app i l (h.trans h')).map (S.mulMap h h' f g) := by
  rw [← cancel_epi (Φ.μ h h' x y).hom]
  simp only [crossed, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% (Φ.μ_naturality h h' f g), Iso.hom_inv_id_assoc, ← Ψ.μ_naturality,
    Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc, a.naturality, b.naturality]

/-- The prescribed values commute with associators. -/
theorem crossed_assoc {h : i ≤ j} {h' : j ≤ l} {h'' : l ≤ p} {a : Compar Φ Ψ i j h}
    {b : Compar Φ Ψ j l h'} {c : Compar Φ Ψ l p h''} {ab : Compar Φ Ψ i l (h.trans h')}
    {bc : Compar Φ Ψ j p (h'.trans h'')} (hab : Compatible a b ab) (hbc : Compatible b c bc)
    (x : S.cell i j h) (y : S.cell j l h') (z : S.cell l p h'') :
    (Φ.app i p ((h.trans h').trans h'')).map (S.assoc h h' h'' x y z).hom ≫
        crossed a bc x (S.mul h' h'' y z) =
      crossed ab c (S.mul h h' x y) z ≫
        (Ψ.app i p ((h.trans h').trans h'')).map (S.assoc h h' h'' x y z).hom := by
  rw [← cancel_epi (Φ.μ (h.trans h') h'' _ z).hom,
    ← cancel_epi (D.mulRight (h.trans h') h'' (Φ.μ h h' x y).hom ((Φ.app l p h'').obj z))]
  rw [reassoc_of% (Φ.μ_assoc h h' h'' x y z)]
  simp only [crossed, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← D.mulHom_id_left h (h'.trans h''), Collage.mulHom_comp_assoc, Category.id_comp,
    hbc y z, ← D.mulHom_id_right (h.trans h') h'', Collage.mulHom_comp_assoc,
    Category.id_comp, hab x y]
  conv_rhs => rw [← Category.comp_id (c.app z), ← Collage.mulHom_comp_assoc,
    D.mulHom_id_right]
  conv_lhs => rw [← Category.comp_id (a.app x), ← Collage.mulHom_comp_assoc,
    D.mulHom_id_left]
  rw [Ψ.μ_assoc, Collage.assoc_naturality_assoc]

/-- The comparison on the long box of comparisons on the two short ones and the point between. -/
theorem existsUnique_compatible {h : i ≤ j} {h' : j ≤ l} (hS : S.Determines h h')
    {a : Compar Φ Ψ i j h} {b : Compar Φ Ψ j l h'} {o : Compar Φ Ψ j j le_rfl}
    (ha : Compatible a o a) (hb : Compatible o b b) :
    ∃! c : Compar Φ Ψ i l (h.trans h'), Compatible a b c := by
  obtain ⟨c, hc⟩ := hS.exists_trans (Φ.good i l _) (Ψ.good i l _) (crossed a b)
    (fun f _ _ g ↦ crossed_naturality a b f g) fun x o' y ↦ crossed_assoc ha hb x o' y
  exact ⟨c, compatible_iff.2 hc, fun c' hc' ↦ hS.ext (Φ.good i l _) (Ψ.good i l _) fun x y ↦
    (compatible_iff.1 hc' x y).trans (hc x y).symm⟩

/-- A compatible comparison is invertible where the two short ones are. -/
theorem Compatible.isIso {h : i ≤ j} {h' : j ≤ l} (hS : S.Determines h h')
    {a : Compar Φ Ψ i j h} {b : Compar Φ Ψ j l h'} {o : Compar Φ Ψ j j le_rfl}
    {c : Compar Φ Ψ i l (h.trans h')} [IsIso a] [IsIso b] [IsIso o]
    (ha : Compatible a o a) (hb : Compatible o b b) (hc : Compatible a b c) : IsIso c := by
  have inv_comp : ∀ {i j l : P} {h : i ≤ j} {h' : j ≤ l} {a : Compar Φ Ψ i j h}
      {b : Compar Φ Ψ j l h'} {c : Compar Φ Ψ i l (h.trans h')} [IsIso a] [IsIso b] [IsIso c],
      Compatible a b c → Compatible (inv a) (inv b) (inv c) := fun {i j l h h' a b c} _ _ _ e ↦ by
    intro x y
    rw [← cancel_mono (c.app (S.mul h h' x y)), Category.assoc, Category.assoc, e x y,
      Collage.mulHom_comp_assoc]
    simp
  obtain ⟨c', hc', -⟩ := existsUnique_compatible hS (inv_comp ha) (inv_comp hb)
  refine ⟨c', hS.ext (Φ.good i l _) (Φ.good i l _) fun x y ↦ ?_,
    hS.ext (Ψ.good i l _) (Ψ.good i l _) fun x y ↦ ?_⟩
  · rw [NatTrans.comp_app, compatible_iff.1 hc, compatible_iff.1 hc', crossed, crossed]
    simp [Collage.mulHom_comp_assoc]
  · rw [NatTrans.comp_app, compatible_iff.1 hc, compatible_iff.1 hc', crossed, crossed]
    simp [Collage.mulHom_comp_assoc]

/-- Compatibility at a point spreads to a point before it: for `i ≤ j ≤ l ≤ p` with composites
through `l` determining, compatibility at the cuts `(i,j,l)`, `(j,l,p)` and `(i,l,p)` gives it at
`(i,j,p)`. -/
theorem Compatible.of_cut_left {h : i ≤ j} {h' : j ≤ l} {h'' : l ≤ p}
    (hS : S.Determines h' h'') {a : Compar Φ Ψ i j h} {b : Compar Φ Ψ j l h'}
    {c : Compar Φ Ψ l p h''} {ab : Compar Φ Ψ i l (h.trans h')}
    {bc : Compar Φ Ψ j p (h'.trans h'')} {d : Compar Φ Ψ i p ((h.trans h').trans h'')}
    (hab : Compatible a b ab) (hbc : Compatible b c bc) (hd : Compatible ab c d) :
    Compatible (h := h) (h' := h'.trans h'') a bc d := by
  refine compatible_iff.2 fun x w ↦ ?_
  let v : (S.comp h (h'.trans h'')).obj x ⋙ Φ.app i p (h.trans (h'.trans h'')) ⟶
      (S.comp h (h'.trans h'')).obj x ⋙ Ψ.app i p (h.trans (h'.trans h'')) :=
    { app := fun w ↦ crossed a bc x w
      naturality := fun w w' g ↦ by
        simpa [SourceCells.mulMap, bimap] using crossed_naturality a bc (𝟙 x) g }
  refine congr_app (hS.ext (η := Functor.whiskerLeft ((S.comp h (h'.trans h'')).obj x) d)
    (θ := v) (S.good_left h _ x (Φ.good i p _)) (S.good_left h _ x (Ψ.good i p _))
    fun y z ↦ ?_) w
  change d.app (S.mul h _ x (S.mul h' h'' y z)) = crossed a bc x (S.mul h' h'' y z)
  rw [← cancel_epi ((Φ.app i p ((h.trans h').trans h'')).map (S.assoc h h' h'' x y z).hom)]
  refine (d.naturality _).trans ?_
  rw [compatible_iff.1 hd, ← crossed_assoc hab hbc]

/-- Compatibility at a point spreads to a point after it: for `i ≤ j ≤ l ≤ p` with composites
through `j` determining, compatibility at the cuts `(i,j,l)`, `(j,l,p)` and `(i,j,p)` gives it at
`(i,l,p)`. -/
theorem Compatible.of_cut_right {h : i ≤ j} {h' : j ≤ l} {h'' : l ≤ p}
    (hS : S.Determines h h') {a : Compar Φ Ψ i j h} {b : Compar Φ Ψ j l h'}
    {c : Compar Φ Ψ l p h''} {ab : Compar Φ Ψ i l (h.trans h')}
    {bc : Compar Φ Ψ j p (h'.trans h'')} {d : Compar Φ Ψ i p ((h.trans h').trans h'')}
    (hab : Compatible a b ab) (hbc : Compatible b c bc)
    (hd : Compatible (h := h) (h' := h'.trans h'') a bc d) :
    Compatible (h := h.trans h') (h' := h'') ab c d := by
  refine compatible_iff.2 fun w z ↦ ?_
  let v : (S.comp (h.trans h') h'').flip.obj z ⋙ Φ.app i p ((h.trans h').trans h'') ⟶
      (S.comp (h.trans h') h'').flip.obj z ⋙ Ψ.app i p ((h.trans h').trans h'') :=
    { app := fun w ↦ crossed ab c w z
      naturality := fun w w' f ↦ by
        simpa [SourceCells.mulMap, bimap] using crossed_naturality ab c f (𝟙 z) }
  refine congr_app (hS.ext (η := Functor.whiskerLeft ((S.comp (h.trans h') h'').flip.obj z) d)
    (θ := v) (S.good_right _ h'' z (Φ.good i p _)) (S.good_right _ h'' z (Ψ.good i p _))
    fun x y ↦ ?_) w
  change d.app (S.mul _ h'' (S.mul h h' x y) z) = crossed ab c (S.mul h h' x y) z
  rw [← cancel_mono ((Ψ.app i p ((h.trans h').trans h'')).map (S.assoc h h' h'' x y z).hom)]
  refine (d.naturality _).symm.trans ?_
  rw [compatible_iff.1 hd, crossed_assoc hab hbc]

end Multimorphism

end BraidedDualizability.BrTensModel

end
