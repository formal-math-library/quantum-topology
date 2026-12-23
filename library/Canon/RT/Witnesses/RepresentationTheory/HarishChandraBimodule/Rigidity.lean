import Canon.RepresentationTheory.HarishChandraBimodule.Rigidity
import Mathlib.CategoryTheory.Pi.Basic

open CategoryTheory

namespace RT.Witnesses.RepresentationTheory.HarishChandraBimodule.Rigidity

variable {U Y : Type} (f : U → Y)

/-- `(Av F)(u) = Σ_{u' : f u' = f u} F u'`, the sum of `F` over the fibre through `u`. -/
abbrev avObj (F : U → Type) (u : U) : Type := Σ u' : {u' // f u' = f u}, F u'

/-- The averaging monad `f^* f_!` on families over `U`. -/
def av : Monad (U → Type) where
  obj F := avObj f F
  map φ u := ↾fun p => ⟨p.1, φ p.1.1 p.2⟩
  η := { app F u := ↾fun x => ⟨⟨u, rfl⟩, x⟩ }
  μ := { app F u := ↾fun p => ⟨⟨p.2.1.1, p.2.1.2.trans p.1.2⟩, p.2.2⟩ }

/-- Change of coefficients `F ↦ S × F` on families over `U`. -/
def coeff (S : Type) : (U → Type) ⥤ (U → Type) where
  obj F u := S × F u
  map φ u := ↾fun p => (p.1, φ u p.2)

/-- `Σ_{u'} S × F u' ≅ S × Σ_{u'} F u'`. -/
def avCoeffIso (S : Type) : coeff S ⋙ (av f : (U → Type) ⥤ (U → Type)) ≅
    (av f : (U → Type) ⥤ (U → Type)) ⋙ coeff S :=
  NatIso.ofComponents (fun F =>
    { hom := fun u => ↾fun p => (p.2.1, ⟨p.1, p.2.2⟩)
      inv := fun u => ↾fun p => ⟨p.2.1, (p.1, p.2.2)⟩ })

/-- `S × -` intertwines the averaging monad of `f` with itself. -/
def avIntertwining (S : Type) : Monad.Intertwining (av f) (av f) (coeff S) where
  hom := (avCoeffIso f S).hom
  isIso_hom := inferInstance
  unit _ := rfl
  mul _ := rfl

/-- The averaging monad of `Bool → Unit` on `Bool`-indexed families, `(Av F)(u) = F false ⊕ F true`
up to relabelling, intertwined with itself by tensoring the coefficients with `Bool`.
Catalogue: rt-con-indcoh-averaging-monad-av-indcoh-u-y-comparison-av-u-y. -/
def boolAvIntertwining :
    Monad.Intertwining (av fun _ : Bool => ()) (av fun _ : Bool => ()) (coeff Bool) :=
  avIntertwining _ Bool

/-- Non-degeneracy: averaging the one-point family over `Bool → Unit` has two distinct points
(`Av ≠ 𝟭`), and the comparison `Σ_{u'} Bool × F u' → Bool × Σ_{u'} F u'` keeps them apart. -/
theorem boolAvIntertwining_nontrivial (s : Bool) :
    ∃ x y : avObj (fun _ : Bool => ()) (fun _ => Bool × Unit) false, x ≠ y ∧
      boolAvIntertwining.hom.app (fun _ => Unit) false x ≠
        boolAvIntertwining.hom.app (fun _ => Unit) false y :=
  ⟨⟨⟨false, rfl⟩, (s, ())⟩, ⟨⟨true, rfl⟩, (s, ())⟩, by simp, fun h => by
    have h2 := congrArg (fun q : Bool × avObj (fun _ : Bool => ()) (fun _ => Unit) false =>
      q.2.1.1) h
    simp [boolAvIntertwining, avIntertwining, avCoeffIso] at h2⟩

end RT.Witnesses.RepresentationTheory.HarishChandraBimodule.Rigidity
