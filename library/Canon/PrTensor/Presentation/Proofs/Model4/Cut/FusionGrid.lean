import Canon.PrTensor.Presentation.Proofs.Model.ColourInduction
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridData
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHom
import Canon.PrTensor.Presentation.Proofs.Model4.Core.Transpose
import Canon.PrTensor.Presentation.Proofs.Model4.Core.TransposeMorphisms
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.FusionCollage

/-!
# Grids of the sub-4-category of braided fusion categories

A plane is fusion when all its boxes are finite semisimple, its boxes degenerate in one direction
multifusion and those degenerate in both fusion.  In characteristic zero a Morita plane is fusion
as soon as its pieces along a cover of either preorder are, and a Morita grid as soon as its planes
over single colours are; the same holds for preservation of compact objects by morphisms.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.IsFusion`, `PlaneHom.IsCompact`,
  `GridData.IsFusion`.

## Main results

* `Plane.IsFusion.of_cover`, `Plane.IsFusion.of_cover_snd`, `PlaneHom.IsCompact.of_cover`,
  `PlaneHom.IsCompact.of_cover_snd`, `Plane.IsFusion.of_hom`.
* `GridData.IsFusion.of_single`.
-/

universe u

open CategoryTheory Limits

namespace BraidedDualizability.BrTensModel

open Canon TensModel Cut

variable {k : Type u} [Field k] {P P₁ P₂ Q Q₁ Q₂ : Type} [Preorder P] [Preorder P₁] [Preorder P₂]
  [Preorder Q] [Preorder Q₁] [Preorder Q₂]

/-- Two maps into a preorder cover it: every interval lies in one image or splits at a point into
one interval of each. -/
def IsCover (f₁ : P₁ →o P) (f₂ : P₂ →o P) : Prop :=
  ∀ i j : P, i ≤ j → (∃ a b, a ≤ b ∧ f₁ a = i ∧ f₁ b = j) ∨
    (∃ a b, a ≤ b ∧ f₂ a = i ∧ f₂ b = j) ∨
      ∃ a b c d, a ≤ b ∧ c ≤ d ∧ f₁ a = i ∧ f₁ b = f₂ c ∧ f₂ d = j

/-- The first `a` edges and the last edge of a simplex cover it. -/
theorem isCover_front_back {a : ℕ} (f : Fin (a + 1) →o Fin (a + 2)) (g : Fin 2 →o Fin (a + 2))
    (hf : ∀ i, f i = i.castSucc) (hg₀ : g 0 = (Fin.last a).castSucc)
    (hg₁ : g 1 = Fin.last (a + 1)) : IsCover f g := fun i j h ↦ by
  by_cases hj : j.val ≤ a
  · exact .inl ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, h, by rw [hf]; rfl, by rw [hf]; rfl⟩
  have hj' : j = Fin.last (a + 1) := Fin.ext (by have := j.isLt; simp; omega)
  by_cases hi : i.val ≤ a
  · exact .inr (.inr ⟨⟨i.val, by omega⟩, Fin.last a, 0, 1, Fin.le_last _, by decide,
      by rw [hf]; rfl, by rw [hf, hg₀], hg₁.trans hj'.symm⟩)
  · exact .inr (.inl ⟨1, 1, le_rfl,
      hg₁.trans (Fin.ext (by have := i.isLt; simp; omega)), hg₁.trans hj'.symm⟩)

namespace Plane

variable {A B : Plane k P Q}

/-- A plane of the sub-4-category of braided fusion categories: boxes are finite semisimple,
those degenerate in one direction multifusion and those degenerate in both fusion, for either
composition. -/
structure IsFusion (A : Plane k P Q) : Prop where
  /-- Every box is finite semisimple. -/
  cell : ∀ i j h p q g, IsFinSemisimple k (A.Cell i j h p q g)
  /-- Boxes degenerate along `P` are multifusion. -/
  rowPoint : ∀ i p q g, MultifusionAt (A.row p q g) i
  /-- Boxes degenerate along `Q` are multifusion. -/
  colPoint : ∀ i j h p, MultifusionAt (A.col i j h) p
  /-- Boxes degenerate in both directions are fusion for composition along `P`. -/
  point : ∀ i p, FusionAt (A.row p p le_rfl) i
  /-- Boxes degenerate in both directions are fusion for composition along `Q`. -/
  point' : ∀ i p, FusionAt (A.col i i le_rfl) p

/-- The transpose of a fusion plane is fusion. -/
theorem IsFusion.transpose (hA : A.IsFusion) : A.transpose.IsFusion where
  cell i j h p q g := hA.cell p q g i j h
  rowPoint i p q g := hA.colPoint p q g i
  colPoint i j h p := hA.rowPoint p i j h
  point i p := hA.point' p i
  point' i p := hA.point p i

/-- Restrictions of fusion planes are fusion. -/
theorem IsFusion.restrict (hA : A.IsFusion) (f : P₁ →o P) (e : Q₁ →o Q) :
    (A.restrict f e).IsFusion where
  cell i j h p q g := hA.cell (f i) (f j) (f.monotone h) (e p) (e q) (e.monotone g)
  rowPoint i p q g := hA.rowPoint (f i) (e p) (e q) (e.monotone g)
  colPoint i j h p := hA.colPoint (f i) (f j) (f.monotone h) (e p)
  point i p := hA.point (f i) (e p)
  point' i p := hA.point' (f i) (e p)

/-- A plane is fusion when it is the target of an equivalence of a fusion plane. -/
theorem IsFusion.of_hom (hA : A.IsFusion) (F : PlaneHom A B)
    (hF : ∀ i j h p q g, ((F.row p q g).app i j h).IsEquivalence) : B.IsFusion where
  cell i j h p q g := by
    have := hF i j h p q g
    have := ((F.row p q g).cocontinuous i j h).additive
    have := ((F.row p q g).cocontinuous i j h).linear
    exact (hA.cell i j h p q g).of_functor ((F.row p q g).app i j h)
  rowPoint i p q g := multifusionAt_of_hom (F.row p q g) (hA.rowPoint i p q g)
  colPoint i j h p := multifusionAt_of_hom (F.col i j h) (hA.colPoint i j h p)
  point i p := fusionAt_of_hom (F.row p p le_rfl) (hA.point i p)
  point' i p := fusionAt_of_hom (F.col i i le_rfl) (hA.point' i p)

variable [CharZero k]

/-- A Morita plane is fusion when its restrictions along a cover of the first preorder are. -/
theorem IsFusion.of_cover (hA : A.IsMorita) {f₁ : P₁ →o P} {f₂ : P₂ →o P} (hf : IsCover f₁ f₂)
    (h₁ : (A.restrict f₁ OrderHom.id).IsFusion) (h₂ : (A.restrict f₂ OrderHom.id).IsFusion) :
    A.IsFusion := by
  have split : ∀ i j : P, i ≤ j → ∀ (R : ∀ i j : P, i ≤ j → Prop),
      (∀ a b (h : a ≤ b), R _ _ (f₁.monotone h)) → (∀ a b (h : a ≤ b), R _ _ (f₂.monotone h)) →
      (∀ i m j (h : i ≤ m) (h' : m ≤ j), (∀ p q g, MultifusionAt (A.row p q g) m) →
        R i m h → R m j h' → R i j (h.trans h')) → ∀ h, R i j h := by
    intro i j h R r₁ r₂ r h'
    rcases hf i j h with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ |
      ⟨a, b, c, d, hab, hcd, rfl, e, rfl⟩
    · exact r₁ a b hab
    · exact r₂ a b hab
    · have hbd : f₁ b ≤ f₂ d := e.symm ▸ f₂.monotone hcd
      refine r _ _ _ (f₁.monotone hab) hbd (fun p q g ↦ h₁.rowPoint b p q g) (r₁ a b hab) ?_
      have : ∀ (x : P) (hx : f₂ c = x) (hx' : x ≤ f₂ d), R x (f₂ d) hx' := by
        rintro x rfl hx'
        exact r₂ c d hcd
      exact this _ e.symm hbd
  have pt : ∀ i, (∃ a, f₁ a = i) ∨ ∃ c, f₂ c = i := fun i ↦ by
    rcases hf i i le_rfl with ⟨a, _, _, h, _⟩ | ⟨a, _, _, h, _⟩ | ⟨a, _, _, _, _, _, h, _, _⟩
    exacts [.inl ⟨a, h⟩, .inr ⟨a, h⟩, .inl ⟨a, h⟩]
  have hcell : ∀ i j h p q g, IsFinSemisimple k (A.Cell i j h p q g) := fun i j h p q g ↦
    split i j h (fun i j h ↦ IsFinSemisimple k (A.Cell i j h p q g))
      (fun a b h ↦ h₁.cell a b h p q g) (fun a b h ↦ h₂.cell a b h p q g)
      (fun _ _ _ h h' hm x y ↦ isFinSemisimple_comp h h' (hA.row p q g) (hm p q g) x y) h
  refine ⟨hcell, fun i p q g ↦ ?_, fun i j h p ↦ ?_, fun i p ↦ ?_, fun i p ↦ ?_⟩
  · rcases pt i with ⟨a, rfl⟩ | ⟨a, rfl⟩
    exacts [h₁.rowPoint a p q g, h₂.rowPoint a p q g]
  · refine split i j h (fun i j h ↦ MultifusionAt (A.col i j h) p)
      (fun a b h ↦ h₁.colPoint a b h p) (fun a b h ↦ h₂.colPoint a b h p)
      (fun i m j h h' hm x y ↦ ?_) h
    exact multifusionAt_of_retracts (A.colProd h h') p x y (hcell i j _ p p le_rfl)
      fun S hS ↦ exists_retract_comp h h' (hA.row p p le_rfl) (hm p p le_rfl)
        (hcell i m h p p le_rfl) (hcell m j h' p p le_rfl) S hS
  · rcases pt i with ⟨a, rfl⟩ | ⟨a, rfl⟩
    exacts [h₁.point a p, h₂.point a p]
  · rcases pt i with ⟨a, rfl⟩ | ⟨a, rfl⟩
    exacts [h₁.point' a p, h₂.point' a p]

/-- A Morita plane is fusion when its restrictions along a cover of the second preorder are. -/
theorem IsFusion.of_cover_snd (hA : A.IsMorita) {f₁ : Q₁ →o Q} {f₂ : Q₂ →o Q}
    (hf : IsCover f₁ f₂) (h₁ : (A.restrict OrderHom.id f₁).IsFusion)
    (h₂ : (A.restrict OrderHom.id f₂).IsFusion) : A.IsFusion := by
  have h := IsFusion.of_cover (A := A.transpose) hA.transpose hf
    ((congrArg IsFusion (A.transpose_restrict OrderHom.id f₁)).mp h₁.transpose)
    ((congrArg IsFusion (A.transpose_restrict OrderHom.id f₂)).mp h₂.transpose)
  exact (congrArg IsFusion A.transpose_transpose).mp h.transpose

end Plane

namespace PlaneHom

variable {A B : Plane k P Q}

/-- A morphism of planes preserves compact objects on every box. -/
def IsCompact (F : PlaneHom A B) : Prop :=
  ∀ i j h p q g, IsCompactPreserving ((F.row p q g).app i j h)

variable [CharZero k] {F : PlaneHom A B}

/-- A morphism of fusion Morita planes preserves compact objects when it does along a cover of the
first preorder. -/
theorem IsCompact.of_cover (hA : A.IsMorita) (hB : B.IsMorita) (hA' : A.IsFusion)
    (hB' : B.IsFusion) {f₁ : P₁ →o P} {f₂ : P₂ →o P} (hf : IsCover f₁ f₂)
    (h₁ : ∀ a b (h : a ≤ b) p q g,
      IsCompactPreserving ((F.row p q g).app (f₁ a) (f₁ b) (f₁.monotone h)))
    (h₂ : ∀ a b (h : a ≤ b) p q g,
      IsCompactPreserving ((F.row p q g).app (f₂ a) (f₂ b) (f₂.monotone h))) :
    F.IsCompact := by
  intro i j h p q g
  rcases hf i j h with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ |
    ⟨a, b, c, d, hab, hcd, rfl, e, rfl⟩
  · exact h₁ a b hab p q g
  · exact h₂ a b hab p q g
  · have hbd : f₁ b ≤ f₂ d := e.symm ▸ f₂.monotone hcd
    have key : ∀ (x : P) (hx : f₂ c = x) (hx' : x ≤ f₂ d),
        IsCompactPreserving ((F.row p q g).app x (f₂ d) hx') := by
      rintro x rfl hx'
      exact h₂ c d hcd p q g
    exact isCompactPreserving_comp (f₁.monotone hab) hbd (hA.row p q g) (hA'.rowPoint _ p q g)
      (hA'.cell _ _ _ p q g) (hA'.cell _ _ _ p q g) (hB.row p q g) (hB'.rowPoint _ p q g)
      (hB'.cell _ _ _ p q g) (hB'.cell _ _ _ p q g) (F.row p q g) (h₁ a b hab p q g)
      (key _ e.symm hbd)

/-- A morphism of fusion Morita planes preserves compact objects when it does along a cover of the
second preorder. -/
theorem IsCompact.of_cover_snd (hA : A.IsMorita) (hB : B.IsMorita) (hA' : A.IsFusion)
    (hB' : B.IsFusion) {f₁ : Q₁ →o Q} {f₂ : Q₂ →o Q} (hf : IsCover f₁ f₂)
    (h₁ : ∀ i j h a b (g : a ≤ b),
      IsCompactPreserving ((F.row (f₁ a) (f₁ b) (f₁.monotone g)).app i j h))
    (h₂ : ∀ i j h a b (g : a ≤ b),
      IsCompactPreserving ((F.row (f₂ a) (f₂ b) (f₂.monotone g)).app i j h)) :
    F.IsCompact := by
  have h := IsCompact.of_cover (F := F.transpose) hA.transpose hB.transpose hA'.transpose
    hB'.transpose hf (fun a b g p q h' ↦ h₁ p q h' a b g) (fun a b g p q h' ↦ h₂ p q h' a b g)
  exact fun i j h' p q g ↦ h p q g i j h'

end PlaneHom

namespace GridData

variable {m : ℕ} {L : GridData k m P Q}

/-- A grid of the sub-4-category of braided fusion categories: all its planes are fusion. -/
def IsFusion (L : GridData k m P Q) : Prop :=
  ∀ S, (L.plane S).IsFusion

/-- Restrictions of fusion grids are fusion. -/
theorem IsFusion.pullback {m' : ℕ} (hL : L.IsFusion) (φ : ColourMap m' m) (f : P₁ →o P)
    (e : Q₁ →o Q) : (L.pullback φ f e).IsFusion :=
  fun S ↦ (hL (φ.toFun S)).restrict f e

/-- Over no colour every plane of a Morita grid is fusion. -/
theorem isFusion_plane_of_isColourEmpty (hL : L.IsMorita) {S : Fin m → Bool}
    (hS : IsColourEmpty S) : (L.plane S).IsFusion where
  cell i j h p q g := isFinSemisimple_of_isFreeOn (hL.isFreeOn hS p q g i j h)
  rowPoint i p q g :=
    (fusionAt_of_point i ((L.one hS).row p q g) (hL.isFreeOn hS p q g i i le_rfl)).multifusionAt
  colPoint i j h p :=
    (fusionAt_of_point p ((L.one hS).col i j h) (hL.isFreeOn hS p p le_rfl i j h)).multifusionAt
  point i p := fusionAt_of_point i ((L.one hS).row p p le_rfl)
    (hL.isFreeOn hS p p le_rfl i i le_rfl)
  point' i p := fusionAt_of_point p ((L.one hS).col i i le_rfl)
    (hL.isFreeOn hS p p le_rfl i i le_rfl)

variable [CharZero k]

/-- The product of two fusion planes in a Morita grid is fusion. -/
theorem isFusion_plane_of_sum (hL : L.IsMorita) {T U W : Fin m → Bool} (s : IsColourSum T U W)
    (hT : (L.plane T).IsFusion) (hU : (L.plane U).IsFusion) : (L.plane W).IsFusion where
  cell i j h p q g := isFinSemisimple_of_isDeligneKellyProduct
    (hL.isDeligneProduct s p q g i j h) (hT.cell i j h p q g) (hU.cell i j h p q g)
  rowPoint i p q g := multifusionAt_of_isDeligneKellyProduct ((L.prod s).row p q g) i
    (hL.isDeligneProduct s p q g i i le_rfl) (hT.rowPoint i p q g) (hU.rowPoint i p q g)
  colPoint i j h p := multifusionAt_of_isDeligneKellyProduct ((L.prod s).col i j h) p
    (hL.isDeligneProduct s p p le_rfl i j h) (hT.colPoint i j h p) (hU.colPoint i j h p)
  point i p := fusionAt_of_isDeligneKellyProduct ((L.prod s).row p p le_rfl) i
    (hL.isDeligneProduct s p p le_rfl i i le_rfl) (hT.point i p) (hU.point i p)
  point' i p := fusionAt_of_isDeligneKellyProduct ((L.prod s).col i i le_rfl) p
    (hL.isDeligneProduct s p p le_rfl i i le_rfl) (hT.point' i p) (hU.point' i p)

/-- A Morita grid is fusion when its planes over single colours are. -/
theorem IsFusion.of_single (hL : L.IsMorita) {single : Fin m → Fin m → Bool}
    (hs : IsSingleColour single) (h : ∀ a, (L.plane (single a)).IsFusion) : L.IsFusion := by
  suffices ∀ (n : ℕ) (S : Fin m → Bool), (Finset.univ.filter fun x ↦ S x = true).card ≤ n →
      (L.plane S).IsFusion from fun S ↦ this _ S le_rfl
  intro n
  induction n with
  | zero =>
    intro S hS
    refine isFusion_plane_of_isColourEmpty hL fun x ↦ ?_
    by_contra hx
    have : x ∈ Finset.univ.filter fun x ↦ S x = true := by simpa using hx
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS)] at this
    exact Finset.notMem_empty x this
  | succ n ih =>
    intro S hS
    by_cases hne : ∃ a, S a = true
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨S', hsum, hS'⟩ := hs.exists_rest ha
      refine isFusion_plane_of_sum hL hsum (h a) (ih S' ?_)
      have hsub : (Finset.univ.filter fun x ↦ S' x = true) ⊆
          (Finset.univ.filter fun x ↦ S x = true).erase a := fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
        exact ⟨fun e ↦ by subst e; simp [hS'] at hx, hsum.apply_right hx⟩
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem (by simpa using ha))
      omega
    · exact isFusion_plane_of_isColourEmpty hL fun x ↦ by simpa using fun e ↦ hne ⟨x, e⟩

end GridData

end BraidedDualizability.BrTensModel
