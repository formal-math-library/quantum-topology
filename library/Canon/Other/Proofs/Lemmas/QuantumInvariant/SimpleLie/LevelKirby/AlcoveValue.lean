import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkColourValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveExpansion

/-!
# Values of links in single weights

The value of a framed link with one weight on each component is the coloured number of any braid
of which it is the closure. At the root of a level the value in any colours is a sum of those in
the weights of the alcove.

## Main results

* `Canon.CartanDatum.IsLinkColourValue.isColouredInvariant_of_single`
* `Canon.CartanDatum.IsLinkColourValue.eq_sum_alcove`
-/

noncomputable section

namespace Canon.CartanDatum

open LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ}

/-- The value of a labelled closure in single weights is its coloured number. -/
theorem IsLinkColourValue.isColouredInvariant_of_single {F : SpatialFramedLink}
    {g : Fin F.numComponents → I → ℕ} {x : ℂ}
    (hx : D.IsLinkColourValue ζ F (fun j => Finsupp.single (g j) 1) x) {n : ℕ} {β : BraidGroup n}
    {f : Fin n → Fin F.numComponents} (hl : β.IsLabelledClosure F f) :
    IsColouredInvariant D (D.quantumParameter ζ) (D.rMatrixRoot ζ)
      (fun j => WeylModule D (D.quantumParameter ζ) (g j)) β f x := by
  classical
  have hD := hx.1
  obtain ⟨y, hy⟩ := exists_isColouredInvariant_weylModule g hD (hD.rMatrixRoot_pow ζ) β f
    fun p => (hl.apply_eq_iff _ p).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  have hmem : ∀ h : Fin F.numComponents → I → ℕ,
      h ∈ (Fintype.piFinset fun j => (Finsupp.single (g j) (1 : ℂ)).support) ↔ h = g := fun h => by
    simp [funext_iff]
  suffices h : D.IsColourValue ζ β f (fun j => Finsupp.single (g j) 1) y from
    (hx.unique ⟨hD, n, β, f, hl, h⟩) ▸ hy
  refine ⟨⟨hl.surjective, hl.apply_eq_iff⟩, fun _ => y, fun h hh => ?_, ?_⟩
  · obtain rfl := (hmem h).1 (by convert hh)
    exact hy
  · refine (Eq.trans (Finset.sum_eq_single g (fun h hh hne => absurd ((hmem h).1 (by convert hh))
      hne) fun hh => absurd ((hmem g).2 rfl) (by convert hh)) ?_).symm
    simp

/-- **The value in any colours is a sum of values in the weights of the alcove.** -/
theorem IsLinkColourValue.eq_sum_alcove {ℓ : ℕ}
    [Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}]
    {a : (I → ℕ) → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → ℂ}
    (ha : ∀ (m : ℕ) (J : Type) [Fintype J] [DecidableEq J] (β : BraidGroup m) (f : Fin m → J)
      (C : J → Colour I ℂ) (x : ℂ)
      (value : (J → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}) → ℂ),
      D.IsColourValue (D.kirbyLevelRoot ℓ) β f C x →
      (∀ h, IsColouredInvariant D (D.quantumParameter (D.kirbyLevelRoot ℓ))
        (D.rMatrixRoot (D.kirbyLevelRoot ℓ))
        (fun j => WeylModule D (D.quantumParameter (D.kirbyLevelRoot ℓ)) (h j).1) β f (value h)) →
      x = ∑ h, (∏ j, (C j).sum fun w r => r * a w (h j)) * value h)
    {F : SpatialFramedLink} {C : Fin F.numComponents → Colour I ℂ} {x : ℂ}
    (hx : D.IsLinkColourValue (D.kirbyLevelRoot ℓ) F C x)
    {v : (Fin F.numComponents → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}) → ℂ}
    (hv : ∀ h, D.IsLinkColourValue (D.kirbyLevelRoot ℓ) F
      (fun j => Finsupp.single (h j).1 1) (v h)) :
    x = ∑ h, (∏ j, (C j).sum fun w r => r * a w (h j)) * v h := by
  classical
  obtain ⟨-, n, β, f, hl, hx⟩ := hx
  exact ha n _ β f C x v hx fun h => (hv h).isColouredInvariant_of_single hl

end Canon.CartanDatum

end
