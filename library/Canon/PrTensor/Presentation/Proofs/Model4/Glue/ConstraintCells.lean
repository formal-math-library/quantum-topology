import Canon.PrTensor.Presentation.Proofs.Model4.Descent.TripleExtension
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.Constraint

/-!
# Source cells of one and of three collages

The cells of a collage, and triples of cells of three collages with componentwise composition, are
source cells whose good functors are those cocontinuous linear in every variable. Where the
compositions through a point are balanced Deligne–Kelly products, composites through it determine
transformations of good functors.

## Main definitions

* `BraidedDualizability.BrTensModel.SourceCells.single`,
  `BraidedDualizability.BrTensModel.SourceCells.triple`.

## Main results

* `BraidedDualizability.BrTensModel.SourceCells.single_determines`,
  `BraidedDualizability.BrTensModel.SourceCells.triple_determines`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace SourceCells

variable {k : Type u} [Field k] {P : Type} [Preorder P]

/-- The cells of one collage. -/
abbrev single (A : Collage k P) : SourceCells k P where
  cell i j h := A.Cell i j h
  category _ _ _ := inferInstance
  comp := A.comp
  assoc := A.assoc
  Good {_ _} _ {_} F := IsCocontinuousLinear k F
  good_left {_ _ _} h h' x {_ _} hF := (A.cocontinuous_left h h' x).comp hF
  good_right {_ _ _} h h' y {_ _} hF := (A.cocontinuous_right h h' y).comp hF

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- Composites through a point with universal composition determine transformations. -/
theorem single_determines {A : Collage k P} {i j l : P} {h : i ≤ j} {h' : j ≤ l}
    (hu : (A.balanced h h').IsBalancedDeligneKellyProduct) :
    (single A).Determines h h' where
  ext hF hF' _ _ e := hu.natTrans_ext hF hF' e
  exists_trans {L} F F' hF hF' t nat bal := by
    refine hu.exists_natTrans hF hF' t (fun {m m'} f n ↦ ?_) (fun m {n n'} g ↦ ?_) bal
    · have e := nat f (𝟙 n)
      simp only [bimap, CategoryTheory.Functor.map_id, Category.comp_id] at e
      exact e
    · have e := nat (𝟙 m) g
      simp only [bimap, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at e
      exact e

section Triple

variable (A B C : Collage k P)

/-- The triples of cells of three collages on a box. -/
abbrev Triple (i j : P) (h : i ≤ j) : Type (u + 1) :=
  A.Cell i j h × B.Cell i j h × C.Cell i j h

/-- Componentwise composition of triples of cells. -/
def tripleComp {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    Triple A B C i j h ⥤ Triple A B C j l h' ⥤ Triple A B C i l (h.trans h') where
  obj x := ((A.comp h h').obj x.1).prod (((B.comp h h').obj x.2.1).prod ((C.comp h h').obj x.2.2))
  map f := NatTrans.prod ((A.comp h h').map f.1)
    (NatTrans.prod ((B.comp h h').map f.2.1) ((C.comp h h').map f.2.2))
  map_id x := by ext y <;> simp
  map_comp f g := by ext y <;> simp

variable {A B C}

/-- A functor out of triples, curried. -/
abbrev curryTriple {i j : P} {h : i ≤ j} {L : Type (u + 1)} [Category.{u} L]
    (F : Triple A B C i j h ⥤ L) : A.Cell i j h ⥤ B.Cell i j h ⥤ C.Cell i j h ⥤ L :=
  Functor.curry.obj F ⋙ Functor.curry

/-- A curried functor acts on three morphisms as the functor does on the triple. -/
theorem map₃_curryTriple {i j : P} {h : i ≤ j} {L : Type (u + 1)} [Category.{u} L]
    (F : Triple A B C i j h ⥤ L) {a a' : A.Cell i j h} (f : a ⟶ a') {b b' : B.Cell i j h}
    (g : b ⟶ b') {c c' : C.Cell i j h} (e : c ⟶ c') :
    map₃ (curryTriple F) f g e = F.map (Prod.mkHom f (Prod.mkHom g e)) := by
  simp [map₃, curryTriple, ← Functor.map_comp]

/-- A functor out of triples is cocontinuous linear in each variable. -/
structure IsCocontinuousTrilinear {i j : P} {h : i ≤ j} {L : PrCode k}
    (F : Triple A B C i j h ⥤ L.Obj) : Prop where
  /-- In the first variable. -/
  fst : ∀ b c, IsCocontinuousLinear k (((curryTriple F).flip.obj b).flip.obj c)
  /-- In the second variable. -/
  snd : ∀ a c, IsCocontinuousLinear k (((curryTriple F).obj a).flip.obj c)
  /-- In the third variable. -/
  trd : ∀ a b, IsCocontinuousLinear k (((curryTriple F).obj a).obj b)

variable (A B C)

/-- Triples of cells of three collages. -/
abbrev triple : SourceCells k P where
  cell i j h := Triple A B C i j h
  category _ _ _ := inferInstance
  comp := tripleComp A B C
  assoc h h' h'' x y z := Iso.prod (A.assoc h h' h'' x.1 y.1 z.1)
    (Iso.prod (B.assoc h h' h'' x.2.1 y.2.1 z.2.1) (C.assoc h h' h'' x.2.2 y.2.2 z.2.2))
  Good {_ _} _ {_} F := IsCocontinuousTrilinear F
  good_left {_ _ _} h h' x {_ F} hF :=
    ⟨fun b c ↦ ((A.cocontinuous_left h h' x.1).comp (hF.fst
          (((B.comp h h').obj x.2.1).obj b)
          (((C.comp h h').obj x.2.2).obj c))).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        simp [curryTriple, tripleComp, NatTrans.prod]),
    fun a c ↦ ((B.cocontinuous_left h h' x.2.1).comp (hF.snd
          (((A.comp h h').obj x.1).obj a)
          (((C.comp h h').obj x.2.2).obj c))).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        simp [curryTriple, tripleComp, NatTrans.prod]),
    fun a b ↦ ((C.cocontinuous_left h h' x.2.2).comp (hF.trd
          (((A.comp h h').obj x.1).obj a)
          (((B.comp h h').obj x.2.1).obj b))).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        simp [curryTriple, tripleComp, NatTrans.prod])⟩
  good_right {_ _ _} h h' y {_ F} hF :=
    ⟨fun b c ↦ ((A.cocontinuous_right h h' y.1).comp (hF.fst
          (((B.comp h h').flip.obj y.2.1).obj b)
          (((C.comp h h').flip.obj y.2.2).obj c))).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        simp [curryTriple, tripleComp, NatTrans.prod]),
    fun a c ↦ ((B.cocontinuous_right h h' y.2.1).comp (hF.snd
          (((A.comp h h').flip.obj y.1).obj a)
          (((C.comp h h').flip.obj y.2.2).obj c))).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        simp [curryTriple, tripleComp, NatTrans.prod]),
    fun a b ↦ ((C.cocontinuous_right h h' y.2.2).comp (hF.trd
          (((A.comp h h').flip.obj y.1).obj a)
          (((B.comp h h').flip.obj y.2.1).obj b))).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
        simp [curryTriple, tripleComp, NatTrans.prod])⟩

variable {A B C}

/-- Composites through a point with universal compositions determine transformations of functors
of triples. -/
theorem triple_determines {i j l : P} {h : i ≤ j} {h' : j ≤ l}
    (hA : (A.balanced h h').IsBalancedDeligneKellyProduct)
    (hB : (B.balanced h h').IsBalancedDeligneKellyProduct)
    (hC : (C.balanced h h').IsBalancedDeligneKellyProduct) :
    (triple A B C).Determines h h' where
  ext {L F F'} hF hF' η θ e := by
    have e' := tripleTrans_ext hA hB hC hF.fst hF.snd hF.trd hF'.fst hF'.snd hF'.trd
      (τ := Functor.whiskerRight (Functor.curry.map η) Functor.curry)
      (τ' := Functor.whiskerRight (Functor.curry.map θ) Functor.curry)
      fun m n m' n' m'' n'' ↦ e (m, (m', m'')) (n, (n', n''))
    ext x
    exact congr_app (congr_app (congr_app e' x.1) x.2.1) x.2.2
  exists_trans {L F F'} hF hF' t nat bal := by
    let t' := fun m n m' n' m'' n'' ↦ t (m, (m', m'')) (n, (n', n''))
    obtain ⟨τ, hτ⟩ := exists_tripleTrans_of_simultaneous hA hB hC hF.fst hF.snd hF.trd hF'.fst
      hF'.snd hF'.trd t'
      (fun {m₀ m} f n m' n' m'' n'' ↦ by
        have e := nat (x := (m₀, (m', m''))) (x' := (m, (m', m''))) (Prod.mkHom f (𝟙 (m', m'')))
          (𝟙 (n, (n', n'')))
        simp [t', curryTriple, tripleComp, bimap, Collage.balanced, NatTrans.prod] at e ⊢
        exact e)
      (fun m {n₀ n} g m' n' m'' n'' ↦ by
        have e := nat (𝟙 (m, (m', m''))) (y := (n₀, (n', n''))) (y' := (n, (n', n'')))
          (Prod.mkHom g (𝟙 (n', n'')))
        simp [t', curryTriple, tripleComp, bimap, Collage.balanced, NatTrans.prod] at e ⊢
        exact e)
      (fun m n {m₀ m'} f n' m'' n'' ↦ by
        have e := nat (x := (m, (m₀, m''))) (x' := (m, (m', m'')))
          (Prod.mkHom (𝟙 m) (Prod.mkHom f (𝟙 m''))) (𝟙 (n, (n', n'')))
        simp [t', curryTriple, tripleComp, bimap, Collage.balanced, NatTrans.prod] at e ⊢
        exact e)
      (fun m n m' {n₀ n'} g m'' n'' ↦ by
        have e := nat (𝟙 (m, (m', m''))) (y := (n, (n₀, n''))) (y' := (n, (n', n'')))
          (Prod.mkHom (𝟙 n) (Prod.mkHom g (𝟙 n'')))
        simp [t', curryTriple, tripleComp, bimap, Collage.balanced, NatTrans.prod] at e ⊢
        exact e)
      (fun m n m' n' {m₀ m''} f n'' ↦ by
        have e := nat (x := (m, (m', m₀))) (x' := (m, (m', m'')))
          (Prod.mkHom (𝟙 m) (Prod.mkHom (𝟙 m') f)) (𝟙 (n, (n', n'')))
        simp [t', curryTriple, tripleComp, bimap, Collage.balanced, NatTrans.prod] at e ⊢
        exact e)
      (fun m n m' n' m'' {n₀ n''} g ↦ by
        have e := nat (𝟙 (m, (m', m''))) (y := (n, (n', n₀))) (y' := (n, (n', n'')))
          (Prod.mkHom (𝟙 n) (Prod.mkHom (𝟙 n') g))
        simp [t', curryTriple, tripleComp, bimap, Collage.balanced, NatTrans.prod] at e ⊢
        exact e)
      (fun m c n m' c' n' m'' c'' n'' ↦ by
        rw [map₃_curryTriple, map₃_curryTriple]
        exact bal (m, (m', m'')) (c, (c', c'')) (n, (n', n'')))
    refine ⟨{ app := fun x ↦ ((τ.app x.1).app x.2.1).app x.2.2, naturality := fun x y f ↦ ?_ },
      fun x y ↦ hτ x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2⟩
    have n₁ := congr_app (congr_app (τ.naturality f.1) x.2.1) x.2.2
    have n₂ := congr_app ((τ.app y.1).naturality f.2.1) x.2.2
    have n₃ := ((τ.app y.1).app y.2.1).naturality f.2.2
    simp only [NatTrans.comp_app] at n₁ n₂
    have eF : ∀ G : Triple A B C i l (h.trans h') ⥤ L.Obj, G.map f =
        ((( curryTriple G).map f.1).app x.2.1).app x.2.2 ≫
          (((curryTriple G).obj y.1).map f.2.1).app x.2.2 ≫
            (((curryTriple G).obj y.1).obj y.2.1).map f.2.2 :=
      fun G ↦ (map₃_curryTriple G f.1 f.2.1 f.2.2).symm
    rw [eF F, eF F', Category.assoc, Category.assoc, n₃]
    simp only [curryTriple, Functor.comp_obj, Functor.comp_map] at n₁ n₂ ⊢
    rw [reassoc_of% n₂, reassoc_of% n₁]

end Triple

end SourceCells

end BraidedDualizability.BrTensModel

end
