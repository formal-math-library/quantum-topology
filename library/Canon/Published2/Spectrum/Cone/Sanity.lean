import Canon.AlgebraicTopology.Spectrum.Symmetric.Linearization.Sanity
import Canon.Published2.Spectrum.Cone

/-!
# Tests of the cone on a spectrum

* A map of spectra extends over the cone exactly if it is homotopic to the constant map, through
  a homotopy compatible with the structure maps.
* A spectrum is a subspectrum of its cone, and every level of the cone is contractible.
* The levels are the smash products of the levels with the interval.
-/

namespace Published2.SpectrumConeTests

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SpectrumCone

/-- A spectrum is a subspectrum of its cone. -/
theorem injective_incl : ∀ (E : SSet.Spectrum.{0}) (n : ℕ) (k : SimplexCategoryᵒᵖ),
    Function.Injective (((incl E).app n).app k) := by
  intro E n k x y h
  have ne : SSet.stdSimplex.const 1 1 k ≠ interval.hom.app k PUnit.unit := fun h =>
    absurd (show (1 : Fin 2) = 0 from congrArg (fun s => s.down.toOrderHom 0) h) (by decide)
  obtain h | ⟨h | h, h' | h'⟩ := Quotient.exact (s := Setoid.collapse _) h
  · exact congrArg Prod.fst h
  · exact h.trans h'.symm
  · exact absurd h' ne
  · exact absurd h ne
  · exact absurd h ne

/-- A map of spectra extends over the cone exactly if it is homotopic to the constant map, through
maps of spectra. -/
theorem exists_extension_iff : ∀ {E F : SSet.Spectrum.{0}} (f : E ⟶ F),
    (∃ g : cone E ⟶ F, incl E ≫ g = f) ↔ ∃ h : ∀ n, E.X n ⊗ Δ[1] ⟶ F.X n,
      (∀ n, (E.base n ▷ Δ[1]) ≫ h n = toUnit _ ≫ F.base n) ∧
      (∀ n k x, (h n).app k (x, SSet.stdSimplex.const 1 0 k) = (F.base n).app k PUnit.unit) ∧
      (∀ n k x, (h n).app k (x, SSet.stdSimplex.const 1 1 k) = (f.app n).app k x) ∧
      ∀ n k x s t, (F.σ n).app k ((h n).app k (x, s), t) =
        (h (n + 1)).app k ((E.σ n).app k (x, t), s) := by
  intro E F f
  constructor
  · rintro ⟨g, rfl⟩
    have hg (n : ℕ) (k : SimplexCategoryᵒᵖ) (p : (E.X n).obj k × (Δ[1] : SSet.{0}).obj k)
        (hp : p.1 = (E.base n).app k PUnit.unit ∨ p.2 = SSet.stdSimplex.const 1 0 k) :
        (g.app n).app k (Quot.mk _ p) = (F.base n).app k PUnit.unit := by
      rw [← g.base]
      exact congrArg ((g.app n).app k) (Quot.sound (Or.inr ⟨hp, Or.inl rfl⟩))
    refine ⟨fun n => PointedSSet.smashQuotπ (Under.mk (E.base n)) interval ≫ g.app n,
      fun n => ?_, fun n k x => ?_, fun n k x => rfl, fun n k x s t => ?_⟩
    · ext k ⟨_, s⟩
      exact hg n k _ (Or.inl rfl)
    · exact hg n k _ (Or.inr rfl)
    · exact (congrArg (fun f => f.app k (Quot.mk _ (x, s), t)) (g.σ n)).symm
  · rintro ⟨h, hb, h₀, h₁, hσ⟩
    have hh (n : ℕ) (k : SimplexCategoryᵒᵖ) (p : (E.X n).obj k × (Δ[1] : SSet.{0}).obj k)
        (hp : p.1 = (E.base n).app k PUnit.unit ∨ p.2 = SSet.stdSimplex.const 1 0 k) :
        (h n).app k p = (F.base n).app k PUnit.unit := by
      obtain ⟨x, s⟩ := p
      obtain rfl | rfl := hp
      · exact congrArg (fun f => f.app k (PUnit.unit, s)) (hb n)
      · exact h₀ n k x
    refine ⟨{
      app := fun n =>
        { app := fun k => TypeCat.ofHom (Quot.lift ((h n).app k) fun a b r =>
            r.elim (congrArg _) fun r => (hh n k a r.1).trans (hh n k b r.2).symm)
          naturality := fun k k' θ => ?_ }
      base := fun n => ?_
      σ := fun n => ?_ }, ?_⟩
    · ext ⟨p⟩
      exact NatTrans.naturality_apply (h n) θ p
    · ext k _
      exact hh n k _ (Or.inl rfl)
    · ext k ⟨⟨x, s⟩, t⟩
      exact (hσ n k x s t).symm
    · exact SSet.Spectrum.Hom.ext (funext fun n => by ext k x; exact h₁ n k x)

/-- The levels of the cone are contractible, by `(x ∧ s, t) ↦ x ∧ min s t`. -/
theorem exists_contraction : ∀ (E : SSet.Spectrum.{0}) (n : ℕ),
    ∃ H : (cone E).X n ⊗ Δ[1] ⟶ (cone E).X n, ∀ k c,
      H.app k (c, SSet.stdSimplex.const 1 0 k) = ((cone E).base n).app k PUnit.unit ∧
        H.app k (c, SSet.stdSimplex.const 1 1 k) = c := by
  intro E n
  let m {k : SimplexCategoryᵒᵖ} (s t : (Δ[1] : SSet.{0}).obj k) : (Δ[1] : SSet.{0}).obj k :=
    SSet.stdSimplex.objMk (SSet.stdSimplex.asOrderHom s ⊓ SSet.stdSimplex.asOrderHom t)
  have ext {k : SimplexCategoryᵒᵖ} {s t : (Δ[1] : SSet.{0}).obj k}
      (h : ∀ i, SSet.stdSimplex.asOrderHom s i = SSet.stdSimplex.asOrderHom t i) : s = t :=
    ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))
  refine ⟨{
    app := fun k => TypeCat.ofHom fun p => Quot.map
      (fun q : (E.X n).obj k × (Δ[1] : SSet.{0}).obj k => (q.1, m q.2 p.2)) (fun a b h => ?_) p.1
    naturality := fun k k' θ => ?_ }, fun k c => ⟨?_, ?_⟩⟩
  · have hb (q : (Δ[1] : SSet.{0}).obj k) (hq : q = interval.hom.app k PUnit.unit) :
        m q p.2 = interval.hom.app k PUnit.unit := by
      subst hq
      exact ext fun i => min_eq_left (Fin.zero_le _)
    exact h.imp (fun h => by rw [h]) fun h => ⟨h.1.imp_right (hb _), h.2.imp_right (hb _)⟩
  · ext ⟨⟨q⟩, t⟩
    rfl
  · obtain ⟨q⟩ := c
    exact Quot.sound (Or.inr ⟨Or.inr (ext fun i => min_eq_right (Fin.zero_le _)), Or.inl rfl⟩)
  · obtain ⟨q⟩ := c
    exact congrArg (Quot.mk _) (Prod.ext rfl (ext fun i => min_eq_left (Fin.le_last _)))

/-- The levels of the cone are the smash products with the interval. -/
theorem nonempty_iso_smash : ∀ (E : SSet.Spectrum.{0}) (n : ℕ),
    Nonempty ((Under.mk ((cone E).base n) : PointedSSet.{0}) ≅
      PointedSSet.smash.obj (Under.mk (E.base n), interval)) :=
  fun _ _ => ⟨PointedSSet.smashQuotIso _ _⟩

end Published2.SpectrumConeTests
