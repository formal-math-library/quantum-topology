/-
Morphisms of pointed objects whose pointing is invertible.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedUnits

/-!
# Morphisms with an invertible pointing

A morphism of pointed objects has an invertible pointing in one representative exactly when in
all. These morphisms contain the invertible ones, compose, cancel on the left, are kept by maps of
marked spaces and detected by a pair of maps which is an equivalence on categories of 1-morphisms.
One with an invertible 1-morphism is invertible.

* `BraidedDualizability.FFT.PointedObj.HasIsoPointing`, `hasIsoPointing_homMk_iff`
* `HasIsoPointing.of_isIso`, `comp`, `of_comp_left`, `map`, `of_map_pair`, `isIso`
-/

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {W W₁ W₂ : SimplicialObject (SimplicialObject SSet.{u})} {S S₁ S₂ : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ₁ : W₁ _⦋0⦌ ⟶ discreteSpace S₁}
  {σ₂ : W₂ _⦋0⦌ ⟶ discreteSpace S₂} {h : IsMarked σ} {h₁ : IsMarked σ₁} {h₂ : IsMarked σ₂}
  {a : MarkedBicat h} {a₁ : MarkedBicat h₁} {a₂ : MarkedBicat h₂}

namespace PointedObj

variable {P Q R : PointedObj a}

/-- A morphism with an invertible pointing. -/
def HasIsoPointing (φ : P ⟶ Q) : Prop :=
  ∃ (f : MarkedArr h P.obj Q.obj) (π : Pointing P.point Q.point f), homMk f π = φ ∧ IsIso π

/-- A morphism has an invertible pointing exactly when any of its pointings is invertible. -/
theorem hasIsoPointing_homMk_iff {f : MarkedArr h P.obj Q.obj}
    {π : Pointing P.point Q.point f} : HasIsoPointing (homMk f π) ↔ IsIso π := by
  refine ⟨fun ⟨f', π', e, hi⟩ => ?_, fun hi => ⟨f, π, rfl, hi⟩⟩
  obtain ⟨φ, rfl⟩ := homMk_eq_homMk_iff.1 e
  have := isIso_horCell (𝟙 P.point.point) φ.hom
  exact inferInstanceAs (IsIso (π' ≫ horCell (𝟙 P.point.point) φ.hom))

namespace HasIsoPointing

variable {φ : P ⟶ Q} {ψ : Q ⟶ R}

/-- Invertible morphisms have invertible pointings. -/
theorem of_isIso (φ : P ⟶ Q) [IsIso φ] : HasIsoPointing φ := by
  obtain ⟨f, π, rfl⟩ := homMk_surjective φ
  exact hasIsoPointing_homMk_iff.2 (isIso_homMk_iff.1 ‹_›).2

/-- Composites of morphisms with invertible pointings have invertible pointings. -/
theorem comp (hφ : HasIsoPointing φ) (hψ : HasIsoPointing ψ) : HasIsoPointing (φ ≫ ψ) := by
  obtain ⟨f, π, rfl, hi⟩ := hφ
  obtain ⟨g, π', rfl, hi'⟩ := hψ
  have := isIso_horCell π (𝟙 g.point)
  rw [homMk_comp, hasIsoPointing_homMk_iff]
  unfold compPointing
  infer_instance

/-- A morphism after one with an invertible pointing has an invertible pointing when the
composite has. -/
theorem of_comp_left (hφ : HasIsoPointing φ) (hc : HasIsoPointing (φ ≫ ψ)) :
    HasIsoPointing ψ := by
  obtain ⟨f, π, rfl, hi⟩ := hφ
  obtain ⟨g, π', rfl⟩ := homMk_surjective ψ
  rw [homMk_comp, hasIsoPointing_homMk_iff] at hc
  have := isIso_horCell π (𝟙 g.point)
  unfold compPointing at hc
  have hk : IsIso (horCell π (𝟙 g.point) ≫ (assocIso P.point f g).hom) := inferInstance
  exact hasIsoPointing_homMk_iff.2 (@IsIso.of_isIso_comp_right _ _ _ _ _ π' _ hk hc)

/-- Images of morphisms with invertible pointings have invertible pointings. -/
theorem map (hφ : HasIsoPointing φ) (F : MarkMap h h₁) (ha : F.obj a = a₁) :
    HasIsoPointing ((mapPointed F ha).map φ) := by
  subst ha
  obtain ⟨f, π, rfl, hi⟩ := hφ
  refine ⟨F.arr f, mapPointing F π, rfl, ?_⟩
  have : IsIso (F.cell π) := h.isPinned.isIso_mapCell h₁.isPinned F.space π
  have hc : IsIso (F.compCell P.point f) := inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ (F.cell π) (F.compCell P.point f) this hc

/-- A pair of maps which is an equivalence on categories of 1-morphisms detects invertible
pointings. -/
theorem of_map_pair (F : MarkMap h h₁) (ha : F.obj a = a₁) (G : MarkMap h h₂)
    (hb : G.obj a = a₂)
    (hp : ∀ b c : MarkedBicat h,
      ((F.pseudofunctor.mapFunctor b c).prod' (G.pseudofunctor.mapFunctor b c)).IsEquivalence)
    (k₁ : HasIsoPointing ((mapPointed F ha).map φ))
    (k₂ : HasIsoPointing ((mapPointed G hb).map φ)) : HasIsoPointing φ := by
  subst ha hb
  obtain ⟨f, π, rfl⟩ := homMk_surjective φ
  have i₁ := (hasIsoPointing_homMk_iff (P := (mapPointed F rfl).obj P)
    (Q := (mapPointed F rfl).obj Q) (f := F.arr f) (π := mapPointing F π)).1 k₁
  have i₂ := (hasIsoPointing_homMk_iff (P := (mapPointed G rfl).obj P)
    (Q := (mapPointed G rfl).obj Q) (f := G.arr f) (π := mapPointing G π)).1 k₂
  unfold mapPointing at i₁ i₂
  have c₁ : IsIso (F.compCell P.point f) := inferInstance
  have c₂ : IsIso (G.compCell P.point f) := inferInstance
  have j₁ : IsIso (F.cell π) := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ c₁ i₁
  have j₂ : IsIso (G.cell π) := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ c₂ i₂
  refine hasIsoPointing_homMk_iff.2 ?_
  have := hp a Q.obj
  let π' : Q.point ⟶ compArr P.point f := π
  let E := (F.pseudofunctor.mapFunctor a Q.obj).prod' (G.pseudofunctor.mapFunctor a Q.obj)
  obtain ⟨v₁, a₁, b₁⟩ := j₁
  obtain ⟨v₂, a₂, b₂⟩ := j₂
  have : IsIso (E.map π') := ⟨(v₁, v₂), Prod.ext a₁ a₂, Prod.ext b₁ b₂⟩
  obtain ⟨v, e₁, e₂⟩ := isIso_of_reflects_iso π' E
  exact ⟨⟨v, e₁, e₂⟩⟩

/-- A morphism with an invertible pointing and an invertible 1-morphism is invertible. -/
theorem isIso {f : MarkedArr h P.obj Q.obj} {π : Pointing P.point Q.point f}
    (hφ : HasIsoPointing (homMk f π)) (hf : IsInvertible (a := P.obj) (b := Q.obj) f) :
    IsIso (homMk f π) :=
  isIso_homMk_iff.2 ⟨hf, hasIsoPointing_homMk_iff.1 hφ⟩

end HasIsoPointing

end PointedObj

end BraidedDualizability.FFT

end
