import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularGamma
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularMem
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictCells

/-!
# Strict cells in the globular part

Strict cells are globular: their ends are cells of the dimension below.  So they are cells of the
globular part of the diagram, over the given ones on the nose in all five dimensions.

## Main definitions and results

* `BraidedDualizability.BrTensModel.globularLiftOne` to `globularLiftFour`: morphisms of each
  dimension between globular ends are globular, with the lemmas `map_globularLiftTwo` to
  `map_globularLiftFour`.
* `BraidedDualizability.BrTensModel.StrictCells4.globular`: the cells in the globular part.
-/

universe u v

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor

variable {n : ℕ}

/-- A morphism between equal ends. -/
def homOfEq {Z : MultiSimplicialSpace.{v} (n + 1)} {x x' y y' : Z.Object} (h : x = x')
    (h' : y = y') (f : (Hom x y).Object) : (Hom x' y').Object :=
  ⟨f.1, h ▸ h' ▸ f.2⟩

namespace IsDegreewiseInjective

/-- The lift of a morphism of morphisms. -/
def liftMor₂ {W X : MultiSimplicialSpace.{v} (n + 1 + 1)} {ι : W ⟶ X}
    (hι : IsDegreewiseInjective ι) {s t : W.Object} {f g : (Hom s t).Object}
    {κ : MultiSimplex n} {d : SimplexCategoryᵒᵖ}
    (z : ((Hom (f.map (MultiSimplicialSpace.mapHom ι s t)) (g.map (MultiSimplicialSpace.mapHom ι s
      t))).obj (op κ)).obj d)
    (w : ((W.slice.obj (op ⦋1⦌)).obj (op ((MultiSimplex.cons n).obj (⦋1⦌, κ)))).obj d)
    (e : (ι.app (op ((MultiSimplex.cons (n + 1)).obj (⦋1⦌,
      (MultiSimplex.cons n).obj (⦋1⦌, κ))))).app d w = z.1.1) :
    ((Hom f g).obj (op κ)).obj d :=
  (hι.mapHom s t).liftMor z (hι.liftMor z.1 w e) (Subtype.ext e)

/-- The lift of a morphism three levels down. -/
def liftMor₃ {W X : MultiSimplicialSpace.{v} (n + 1 + 1 + 1)} {ι : W ⟶ X}
    (hι : IsDegreewiseInjective ι) {s t : W.Object} {f g : (Hom s t).Object}
    {v v' : (Hom f g).Object} {κ : MultiSimplex n} {d : SimplexCategoryᵒᵖ}
    (z : ((Hom (v.map (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom ι s t) f g))
      (v'.map (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom ι s t) f g))).obj (op
        κ)).obj d)
    (w : ((W.slice.obj (op ⦋1⦌)).obj (op ((MultiSimplex.cons (n + 1)).obj (⦋1⦌,
      (MultiSimplex.cons n).obj (⦋1⦌, κ))))).obj d)
    (e : (ι.app (op ((MultiSimplex.cons (n + 1 + 1)).obj (⦋1⦌,
      (MultiSimplex.cons (n + 1)).obj (⦋1⦌,
        (MultiSimplex.cons n).obj (⦋1⦌, κ)))))).app d w = z.1.1.1) :
    ((Hom v v').obj (op κ)).obj d :=
  ((hι.mapHom s t).mapHom f g).liftMor z (hι.liftMor₂ z.1 w e) (Subtype.ext (Subtype.ext e))

/-- The lift of a morphism four levels down. -/
def liftMor₄ {W X : MultiSimplicialSpace.{v} (n + 1 + 1 + 1 + 1)} {ι : W ⟶ X}
    (hι : IsDegreewiseInjective ι) {s t : W.Object} {f g : (Hom s t).Object}
    {v v' : (Hom f g).Object} {p q : (Hom v v').Object} {κ : MultiSimplex n}
    {d : SimplexCategoryᵒᵖ}
    (z : ((Hom (p.map (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom
      (MultiSimplicialSpace.mapHom ι s t) f g) v v'))
      (q.map (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom
        ι s t) f g) v v'))).obj (op κ)).obj d)
    (w : ((W.slice.obj (op ⦋1⦌)).obj (op ((MultiSimplex.cons (n + 1 + 1)).obj (⦋1⦌,
      (MultiSimplex.cons (n + 1)).obj (⦋1⦌, (MultiSimplex.cons n).obj (⦋1⦌, κ)))))).obj d)
    (e : (ι.app (op ((MultiSimplex.cons (n + 1 + 1 + 1)).obj (⦋1⦌,
      (MultiSimplex.cons (n + 1 + 1)).obj (⦋1⦌, (MultiSimplex.cons (n + 1)).obj (⦋1⦌,
        (MultiSimplex.cons n).obj (⦋1⦌, κ))))))).app d w = z.1.1.1.1) :
    ((Hom p q).obj (op κ)).obj d :=
  ((hι.mapHom s t).mapHom f g).liftMor₂ (κ := κ) z (hι.liftMor₂ z.1.1 w e)
    (Subtype.ext (Subtype.ext e))

variable {W Z : MultiSimplicialSpace.{v} 4} {ι : W ⟶ Z}

/-- The lift of a 3-morphism. -/
def liftThree (hι : IsDegreewiseInjective ι) {s t : W.Object} {f g : (Hom s t).Object}
    {v v' : (Hom f g).Object}
    (z : (Hom (v.map (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom ι s t) f g)) (v'.map
      (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom ι s t) f g))).Object)
    (w : ((W.slice.obj (op ⦋1⦌)).obj (op ((MultiSimplex.cons 2).obj (⦋1⦌,
      (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1))))).obj (op ⦋0⦌))
    (e : (ι.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌,
      (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)))))).app (op ⦋0⦌) w = z.1.1.1) :
    (Hom v v').Object := by
  have h := @liftMor₃ 1 W Z ι hι s t f g v v' (MultiSimplex.zero 1) (op ⦋0⦌)
  dsimp only [Nat.reduceAdd] at h
  exact h z w e

/-- The lift of a 4-morphism. -/
def liftFour (hι : IsDegreewiseInjective ι) {s t : W.Object} {f g : (Hom s t).Object}
    {v v' : (Hom f g).Object} {p q : (Hom v v').Object}
    (z : (Hom (p.map (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom
      (MultiSimplicialSpace.mapHom ι s t) f g) v v'))
      (q.map (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom
        ι s t) f g) v v'))).Object)
    (w : ((W.slice.obj (op ⦋1⦌)).obj (op ((MultiSimplex.cons 2).obj (⦋1⦌,
      (MultiSimplex.cons 1).obj (⦋1⦌, (MultiSimplex.cons 0).obj (⦋1⦌,
        MultiSimplex.zero 0)))))).obj (op ⦋0⦌))
    (e : (ι.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌,
      (MultiSimplex.cons 1).obj (⦋1⦌, (MultiSimplex.cons 0).obj (⦋1⦌,
        MultiSimplex.zero 0))))))).app (op ⦋0⦌) w = z.1.1.1.1) :
    (Hom p q).Object := by
  have h := @liftMor₄ 0 W Z ι hι s t f g v v' p q (MultiSimplex.zero 0) (op ⦋0⦌)
  dsimp only [Nat.reduceAdd] at h
  exact h z w e

/-- The inclusion sends the lift to the given 4-morphism. -/
theorem map_liftFour (hι : IsDegreewiseInjective ι) {s t : W.Object} {f g : (Hom s t).Object}
    {v v' : (Hom f g).Object} {p q : (Hom v v').Object}
    (z : (Hom (p.map (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom
      (MultiSimplicialSpace.mapHom ι s t) f g) v v'))
      (q.map (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom
        ι s t) f g) v v'))).Object)
    (w : ((W.slice.obj (op ⦋1⦌)).obj (op ((MultiSimplex.cons 2).obj (⦋1⦌,
      (MultiSimplex.cons 1).obj (⦋1⦌, (MultiSimplex.cons 0).obj (⦋1⦌,
        MultiSimplex.zero 0)))))).obj (op ⦋0⦌))
    (e : (ι.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌,
      (MultiSimplex.cons 1).obj (⦋1⦌, (MultiSimplex.cons 0).obj (⦋1⦌,
        MultiSimplex.zero 0))))))).app (op ⦋0⦌) w = z.1.1.1.1) :
    (hι.liftFour z w e).map (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom
      (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom ι s t) f g) v v') p q) = z :=
  Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext e)))

/-- The cell of the lift is the given one. -/
theorem val_liftFour (hι : IsDegreewiseInjective ι) {s t : W.Object} {f g : (Hom s t).Object}
    {v v' : (Hom f g).Object} {p q : (Hom v v').Object}
    (z : (Hom (p.map (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom
      (MultiSimplicialSpace.mapHom ι s t) f g) v v'))
      (q.map (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom (MultiSimplicialSpace.mapHom
        ι s t) f g) v v'))).Object)
    (w : ((W.slice.obj (op ⦋1⦌)).obj (op ((MultiSimplex.cons 2).obj (⦋1⦌,
      (MultiSimplex.cons 1).obj (⦋1⦌, (MultiSimplex.cons 0).obj (⦋1⦌,
        MultiSimplex.zero 0)))))).obj (op ⦋0⦌))
    (e : (ι.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌,
      (MultiSimplex.cons 1).obj (⦋1⦌, (MultiSimplex.cons 0).obj (⦋1⦌,
        MultiSimplex.zero 0))))))).app (op ⦋0⦌) w = z.1.1.1.1) :
    (hι.liftFour z w e).1.1.1.1 = w :=
  rfl

end IsDegreewiseInjective

variable {k : Type u} [Field k] {S : SubBrTens k} {X : GammaSpace.{u + 1} 4}

/-- The inclusion of the globular part at one point. -/
abbrev globularLevelι (X : GammaSpace.{u + 1} 4) (m : ℕ) :
    (globularGamma X).level m ⟶ X.level m :=
  globularι (X.level m)

theorem isDegreewiseInjective_globularLevelι (X : GammaSpace.{u + 1} 4) (m : ℕ) :
    IsDegreewiseInjective (globularLevelι X m) :=
  isDegreewiseInjective_globularι _

section Lifts

variable {m : ℕ} {x y : (X.level m).Object}

/-- A morphism in the globular part. -/
def globularLiftOne (f : (Hom x y).Object) :
    (Hom (X := (globularGamma X).level m) (globularObject x) (globularObject y)).Object :=
  (isDegreewiseInjective_globularLevelι X m).liftMor f
    ⟨f.1, mem_globular_hom _ (mem_globular_zeroIndex _)⟩ rfl

variable {f g : (Hom x y).Object}

/-- A morphism of morphisms in the globular part. -/
def globularLiftTwo (v : (Hom f g).Object) :
    (Hom (globularLiftOne f) (globularLiftOne g)).Object :=
  ((isDegreewiseInjective_globularLevelι X m).mapHom _ _).liftMor v
    ((isDegreewiseInjective_globularLevelι X m).liftMor v.1
      ⟨v.1.1, mem_globular_hom _ (mem_globular_hom _ (mem_globular_zeroIndex v))⟩ rfl) rfl

/-- The inclusion sends the lift to the given morphism of morphisms. -/
theorem map_globularLiftTwo (v : (Hom f g).Object) :
    (globularLiftTwo v).map (mapHom (mapHom (globularLevelι X m) (globularObject x)
      (globularObject y)) (globularLiftOne f) (globularLiftOne g)) = v :=
  Subtype.ext (Subtype.ext rfl)

variable {v w : (Hom f g).Object}

/-- A 3-morphism in the globular part. -/
def globularLiftThree (p : (Hom v w).Object) :
    (Hom (globularLiftTwo v) (globularLiftTwo w)).Object :=
  IsDegreewiseInjective.liftThree (isDegreewiseInjective_globularLevelι X m)
    (s := globularObject x) (t := globularObject y) (f := globularLiftOne f)
    (g := globularLiftOne g) (v := globularLiftTwo v) (v' := globularLiftTwo w)
    (homOfEq (map_globularLiftTwo v).symm (map_globularLiftTwo w).symm p)
    ⟨p.1.1.1, mem_globular_hom _ (mem_globular_hom _ (mem_globular_hom _
      (mem_globular_zeroIndex p)))⟩ rfl

/-- The inclusion sends the lift to the given 3-morphism. -/
theorem map_globularLiftThree (p : (Hom v w).Object) :
    (globularLiftThree p).map (mapHom (mapHom (mapHom (globularLevelι X m) (globularObject x)
      (globularObject y)) (globularLiftOne f) (globularLiftOne g)) (globularLiftTwo v)
        (globularLiftTwo w)) = p :=
  Subtype.ext (Subtype.ext (Subtype.ext rfl))

variable {p q : (Hom v w).Object}

/-- A 4-morphism in the globular part. -/
def globularLiftFour (t : (Hom p q).Object) :
    (Hom (globularLiftThree p) (globularLiftThree q)).Object :=
  IsDegreewiseInjective.liftFour (isDegreewiseInjective_globularLevelι X m)
    (s := globularObject x) (t := globularObject y) (f := globularLiftOne f)
    (g := globularLiftOne g) (v := globularLiftTwo v) (v' := globularLiftTwo w)
    (p := globularLiftThree p) (q := globularLiftThree q)
    (homOfEq (map_globularLiftThree p).symm (map_globularLiftThree q).symm t)
    ⟨t.1.1.1.1, mem_globular_hom _ (mem_globular_hom _ (mem_globular_hom _
      (mem_globular_hom _ (mem_globular_zeroIndex t))))⟩ rfl

/-- The inclusion sends the lift to the given 4-morphism. -/
theorem map_globularLiftFour (t : (Hom p q).Object) :
    (globularLiftFour t).map (mapHom (mapHom (mapHom (mapHom (globularLevelι X m)
      (globularObject x) (globularObject y)) (globularLiftOne f) (globularLiftOne g))
        (globularLiftTwo v) (globularLiftTwo w)) (globularLiftThree p) (globularLiftThree q)) =
      homOfEq (map_globularLiftThree p).symm (map_globularLiftThree q).symm t :=
  IsDegreewiseInjective.map_liftFour _ _ _ _

/-- The cell of the lift of a 4-morphism is that of the 4-morphism. -/
theorem val_globularLiftFour (t : (Hom p q).Object) :
    (globularLiftFour t).1.1.1.1.1 = t.1.1.1.1 := by
  unfold globularLiftFour
  exact congrArg Subtype.val
    (IsDegreewiseInjective.val_liftFour (isDegreewiseInjective_globularLevelι X m) _ _ _)

end Lifts

namespace StrictCells4

variable (K : StrictCells4 S X)

/-- The strict cells in the globular part of the diagram. -/
def globular : StrictCells4 S (globularGamma X) :=
  ⟨fun A => globularObject (K.obj A), fun C => globularLiftOne (K.one C),
    fun M => globularLiftTwo (K.two M), fun F => globularLiftThree (K.three F),
    fun η => globularLiftFour (K.four η)⟩

end StrictCells4

end BraidedDualizability.BrTensModel

end
