import Canon.Lemmas.PrTensor.Proofs.PrOp2.UniversalCell
import Canon.Lemmas.PrTensor.PrOp2.Charts
import Canon.PrTensor.Presentation.Proofs.GridPoints.UniversalVariables
import Canon.Bridge.Proofs.PrTensor.GridPoints.Variables

/-!
# Functors on charts that depend on some of the members

A functor on a chart of a finite family of presentable categories depends on some of the members of
the family if it is read as a functor of these members, cocontinuous and linear in each.  A functor
between two charts whose coordinates depend on disjoint sets of members is a 1-cell, and this 1-cell
has universal coordinates if the coordinates are universal functors.

## Main definitions and results

* `PrTensor.PrOp2.Chart.IsWord`: a functor depends only on given members.
* `PrTensor.PrOp2.Chart.IsUniversalWord`: it is universal as a functor of these members.
* `PrTensor.PrOp2.Chart.isHom_of_isWord`: functors between charts that are 1-cells.
* `PrTensor.PrOp2.Chart.Reading.isUniversalHom`: 1-cells with universal coordinates.
-/

universe u

noncomputable section

open CategoryTheory

namespace PrTensor.PrOp2.Chart

section Words

variable {k : Type u} [CommRing k] {X Y : Chart k} {D D₁ D₂ : Type (u + 1)} [Category.{u} D]
  [Category.{u} D₁] [Category.{u} D₂] [Preadditive D] [Preadditive D₁] [Preadditive D₂] [Linear k D]
  [Linear k D₁] [Linear k D₂] {A A₁ A₂ : Fin X.family.size → Prop}

variable (X) in
/-- A functor on a chart depends only on the members in `A` of the family, and is cocontinuous and
linear in each of them. -/
def IsWord (A : Fin X.family.size → Prop) (F : X.carrier ⥤ D) : Prop :=
  ∃ W : X.family.total ⥤ D, IsFunctorOf k A W ∧ Nonempty (X.spine ⋙ W ≅ F)

/-- The members can be described in another way. -/
theorem IsWord.congr {F : X.carrier ⥤ D} (h : ∀ c, A c ↔ A₁ c) (hF : X.IsWord A F) :
    X.IsWord A₁ F := by
  obtain rfl : A = A₁ := funext fun c => propext (h c)
  exact hF

/-- A functor that is isomorphic to a constant one depends on no member. -/
theorem isWord_const (hA : ∀ c, ¬ A c) {F : X.carrier ⥤ D} {d : D}
    (i : (Functor.const X.carrier).obj d ≅ F) : X.IsWord A F :=
  ⟨(Functor.const _).obj d, (isFunctorOf_const (k := k) d).congr fun c => ⟨False.elim, hA c⟩, ⟨i⟩⟩

/-- A functor of two variables, applied to functors of disjoint sets of members, depends on all of
these. -/
theorem IsWord.prod (hA : ∀ c, A c ↔ A₁ c ∨ A₂ c) (hA' : ∀ c, A₁ c → ¬ A₂ c)
    {F₁ : X.carrier ⥤ D₁} (h₁ : X.IsWord A₁ F₁) {F₂ : X.carrier ⥤ D₂} (h₂ : X.IsWord A₂ F₂)
    {T : D₁ ⥤ D₂ ⥤ D} (hT : Canon.IsCocontinuousBilinear k T) {F : X.carrier ⥤ D}
    (i : F₁.prod' F₂ ⋙ Functor.uncurry.obj T ≅ F) : X.IsWord A F := by
  obtain ⟨W₁, hW₁, ⟨i₁⟩⟩ := h₁
  obtain ⟨W₂, hW₂, ⟨i₂⟩⟩ := h₂
  have h {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C] {H : C ⥤ D}
      (hH : Canon.IsCocontinuousLinear k H) := And.intro hH.1 (And.intro hH.2 hH.3)
  exact ⟨W₁.prod' W₂ ⋙ Functor.uncurry.obj T, hW₁.prod hA hA' hW₂ (fun x => h (hT.1 x))
    fun y => h (hT.2 y), ⟨Functor.isoWhiskerRight (NatIso.ofComponents
      (fun x => Iso.prod (i₁.app x) (i₂.app x))
      fun f => Prod.ext (i₁.hom.naturality f) (i₂.hom.naturality f) :
        X.spine ⋙ W₁.prod' W₂ ≅ F₁.prod' F₂) (Functor.uncurry.obj T) ≪≫ i⟩⟩

/-- Composition with a cocontinuous linear functor does not change the members. -/
theorem IsWord.comp {F : X.carrier ⥤ D₁} (hF : X.IsWord A F) {H : D₁ ⥤ D}
    (hH : Canon.IsCocontinuousLinear k H) : X.IsWord A (F ⋙ H) := by
  obtain ⟨W, hW, ⟨i⟩⟩ := hF
  obtain ⟨_, _, _⟩ := hH
  exact ⟨W ⋙ H, hW.comp H, ⟨Functor.isoWhiskerRight i H⟩⟩

/-- A functor between charts is a 1-cell if each of its coordinates depends only on the members that
are sent to it. -/
theorem isHom_of_isWord {F : X.carrier ⥤ Y.carrier}
    {α : Fin X.family.size → Option (Fin Y.family.size)}
    (h : ∀ j, X.IsWord (fun i => α i = some j)
      (F ⋙ Y.spine ⋙ Pi.eval (fun j => (Y.family.cat j).carrier) j)) : IsHom X Y (α, F) := by
  choose W hW i using h
  exact ⟨⟨(α, Functor.pi' W), hW⟩, rfl, ⟨NatIso.pi' fun j => (i j).some⟩⟩

end Words

section Universal

variable {k : Type u} [Field k] {X Y : Chart k} {D D₁ D₂ : Pr.{u, u, u + 1} k}
  {A A₁ A₂ : Fin X.family.size → Prop}

variable (X) in
/-- A functor on a chart depends only on the members in `A` of the family, and it is universal as a
functor of these. -/
def IsUniversalWord (A : Fin X.family.size → Prop) (F : X.carrier ⥤ D.carrier) : Prop :=
  ∃ W : X.family.total ⥤ D.carrier,
    IsUniversalOf (C := X.family.cat) A W ∧ Nonempty (X.spine ⋙ W ≅ F)

/-- The members can be described in another way. -/
theorem IsUniversalWord.congr {F : X.carrier ⥤ D.carrier} (h : ∀ c, A c ↔ A₁ c)
    (hF : X.IsUniversalWord A F) : X.IsUniversalWord A₁ F := by
  obtain rfl : A = A₁ := funext fun c => propext (h c)
  exact hF

/-- A functor that is isomorphic to a constant one, whose value generates its category freely, is
universal for no members. -/
theorem isUniversalWord_const (hA : ∀ c, ¬ A c) {F : X.carrier ⥤ D.carrier} {d : D.carrier}
    (hd : BraidedDualizability.TensModel.IsFreeOn k d)
    (i : (Functor.const X.carrier).obj d ≅ F) : X.IsUniversalWord A F :=
  ⟨_, isUniversalOf_const hA hd, ⟨i⟩⟩

/-- A Deligne–Kelly product, applied to universal functors of disjoint sets of members, is
universal. -/
theorem IsUniversalWord.prod (hA : ∀ c, A c ↔ A₁ c ∨ A₂ c) (hA' : ∀ c, A₁ c → ¬ A₂ c)
    {F₁ : X.carrier ⥤ D₁.carrier} (h₁ : X.IsUniversalWord A₁ F₁) {F₂ : X.carrier ⥤ D₂.carrier}
    (h₂ : X.IsUniversalWord A₂ F₂) {T : D₁.carrier ⥤ D₂.carrier ⥤ D.carrier}
    (hT : Canon.IsDeligneKellyProduct k T) {F : X.carrier ⥤ D.carrier}
    (i : F₁.prod' F₂ ⋙ Functor.uncurry.obj T ≅ F) : X.IsUniversalWord A F := by
  obtain ⟨W₁, hW₁, ⟨i₁⟩⟩ := h₁
  obtain ⟨W₂, hW₂, ⟨i₂⟩⟩ := h₂
  exact ⟨W₁.prod' W₂ ⋙ Functor.uncurry.obj T, hW₁.prod hA hA' hW₂ hT,
    ⟨Functor.isoWhiskerRight (NatIso.ofComponents (fun x => Iso.prod (i₁.app x) (i₂.app x))
      fun f => Prod.ext (i₁.hom.naturality f) (i₂.hom.naturality f) :
        X.spine ⋙ W₁.prod' W₂ ≅ F₁.prod' F₂) (Functor.uncurry.obj T) ≪≫ i⟩⟩

open FactorizationHomology.Bridge in
/-- A 1-cell that is read as a functor has universal coordinates if the coordinates of the functor
are universal. -/
theorem Reading.isUniversalHom {F : X.carrier ⥤ Y.carrier} {f : X.family ⟶ Y.family}
    (δ : Reading F f) {α : Fin X.family.size → Option (Fin Y.family.size)} (hα : f.index = α)
    (h : ∀ j, X.IsUniversalWord (D := Y.family.cat j) (fun i => α i = some j)
      (F ⋙ Y.spine ⋙ Pi.eval (fun j => (Y.family.cat j).carrier) j)) : IsUniversalHom f := by
  subst hα
  intro j
  obtain ⟨W, ⟨G, hG, rfl⟩, ⟨i⟩⟩ := h j
  obtain ⟨G', -, hG'⟩ := exists_coord f rfl j
  let P := Pi.comap (fun i => (X.family.cat i).carrier)
    (Subtype.val : {i // f.index i = some j} → Fin X.family.size)
  let E := Pi.eval (fun j => (Y.family.cat j).carrier) j
  let e₀ : P ⋙ G ≅ f.functor ⋙ E := ((Functor.whiskeringLeft _ _ _).obj X.spine).preimageIso
    (i ≪≫ Functor.isoWhiskerRight δ.symm E)
  let e : P ⋙ G ≅ P ⋙ G' := e₀ ≪≫ eqToIso hG'
  have hP (A B) := bijective_whiskerLeft_comap X.family.cat
    (Subtype.val_injective (p := fun i => f.index i = some j)) (D := (Y.family.cat j).carrier) A B
  obtain ⟨η, hη⟩ := (hP G G').2 e.hom
  obtain ⟨θ, hθ⟩ := (hP G' G).2 e.inv
  refine ⟨G', hG.of_iso ⟨η, θ, (hP G G).1 ?_, (hP G' G').1 ?_⟩, hG'⟩
  · exact (Functor.whiskerLeft_comp _ _ _).trans
      ((congrArg₂ (· ≫ ·) hη hθ).trans e.hom_inv_id)
  · exact (Functor.whiskerLeft_comp _ _ _).trans
      ((congrArg₂ (· ≫ ·) hθ hη).trans e.inv_hom_id)

end Universal

end PrTensor.PrOp2.Chart
